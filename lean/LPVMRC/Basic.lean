import LPVMRC.Matrix

/-!
# Problem setting, data matrices and data equations (Sections 2–3 of the paper)

Lean 4 / Mathlib formalization accompanying

  M. Mejari, M. Banitalebi Dehkordi, D. Piga,
  *Direct data-driven model-reference control for LPV systems with finite data stability
  verification*, Automatica.

## Conventions

* Index types: `n` (state), `m` (input), `s` (scheduling). The space `ℝ^{ns}` is indexed by
  `s × n`, the regressor space `ℝ^{m+ns}` by `m ⊕ s × n`, time by `Fin T`.
* `Aᵀ` is the transpose, `A.PosDef` is `A ≻ 0`, `(-A).PosDef` is `A ≺ 0`, and `A ≤ B` is the
  Loewner order `(B - A).PosSemidef` (`open scoped MatrixOrder`).
* `‖A‖` is the spectral norm (`open scoped Matrix.Norms.L2Operator`), `vnorm x = ‖x‖₂`.

## Dictionary

| paper                                         | Lean                                   |
|-----------------------------------------------|----------------------------------------|
| `F_p = p ⊗ Iₙ`                                | `Fp p`                                 |
| `[A¹ ⋯ Aˢ]` (`𝐀_o, 𝐀_M, 𝐁_M, 𝐊_x, 𝐊_r`)      | `stack A`                              |
| `𝒜(p) = ∑ᵢ pⁱAⁱ`                              | `lpv A p`                              |
| `p ⊗ x`                                       | `kron p x`                             |
| `ℙ = conv{𝗉ʲ}`, eq. (2)                       | `Pset vert`                            |
| system (1), Assumption 1                      | `Signals`, `IsTraj`                    |
| `U₀, X₀(p), X₁`, eq. (7)                      | `D.U0 T`, `D.X0p T`, `D.X1 T`          |
| `X⁰₀(p), X⁰₁`, eq. (8)                         | `D.Xo0p T`, `D.Xo1 T`                  |
| `V₀, V₁, V₀(p)`, eq. (9)                      | `D.V0 T`, `D.V1 T`, `D.V0p T`          |
| `Φ_p`, eq. (11); `Φ⁰_p`; `Φⁱᵛ_p`              | `D.Phi T`, `D.Phio T`, `D.Phiiv T`     |
| `X̄₁, X̄₀, Ū₀`, eq. (12)                       | `D.Xbar1 T`, `D.Xbar0 T`, `D.Ubar0 T`  |
| `Σ_p`, eq. (15)                                | `D.Sigma T`                            |
| `X̄⁰₁, X̄⁰₀` (noise-free) and `Σ⁰_p`             | `D.Xobar1 T`, `D.Xobar0 T`, `D.Sigmao T`|
| `X̄ⁱᵛ₀, X̄ⁱᵛ₁`, eq. (36); `Ūⁱᵛ₀`, `Σⁱᵛ_p`       | `D.Xiv0 T`, `D.Xiv1 T`, `D.Uiv T`, `D.Sigiv T` |
| `R = Φⁱᵛ_p(Φⁱᵛ_p)ᵀ/T` (Section 5)          | `D.Riv T`                              |
| `W₀ = 𝐀_oV₀(p) - V₁`, `W̄₀`, `W̄ⁱᵛ₀`             | `D.W0 T Ao`, `D.Wbar0 T Ao`, `D.Wiv T Ao` |
| data equations (10), (14)                     | `data_eq`, `Xbar1_eq`, `Xiv1_eq`       |
| closed loop (38)                              | `closedLoop_iv`                        |
| Lyapunov function (21)–(22)                    | `lyapV`                                |
| stability certificate of Proposition 2        | `IsBiquadLyapunov`                     |
| Assumption 3 (persistency of excitation)      | `PE`                                   |
| matching conditions (19)                      | `Matching`                             |
-/

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace LPVMRC

noncomputable section

variable {n m s : Type*} [Fintype n] [Fintype m] [Fintype s]
  [DecidableEq n] [DecidableEq m] [DecidableEq s]

/-! ## Scheduling dependence -/

/-- `F_p = p ⊗ Iₙ ∈ ℝ^{ns×n}`. -/
def Fp (p : s → ℝ) : Matrix (s × n) n ℝ :=
  Matrix.of fun ik l => if ik.2 = l then p ik.1 else 0

/-- Horizontal stacking `[A¹ ⋯ Aˢ] ∈ ℝ^{a×ns}` of `s` blocks `Aⁱ ∈ ℝ^{a×n}`. -/
def stack {a : Type*} (A : s → Matrix a n ℝ) : Matrix a (s × n) ℝ :=
  Matrix.of fun k il => A il.1 k il.2

/-- Linear scheduling dependence `𝒜(p) = ∑ᵢ pⁱ Aⁱ`. -/
def lpv {a : Type*} (A : s → Matrix a n ℝ) (p : s → ℝ) : Matrix a n ℝ :=
  ∑ i, p i • A i

/-- `p ⊗ x ∈ ℝ^{ns}`. -/
def kron (p : s → ℝ) (x : n → ℝ) : s × n → ℝ := fun ik => p ik.1 * x ik.2

/-- The polytopic scheduling set (2), `ℙ = conv{𝗉¹, …, 𝗉^{n_v}}`, given by its vertices. -/
def Pset {ι : Type*} (vert : ι → s → ℝ) : Set (s → ℝ) := convexHull ℝ (Set.range vert)

@[simp] lemma Fp_apply (p : s → ℝ) (ik : s × n) (l : n) :
    (Fp p : Matrix (s × n) n ℝ) ik l = if ik.2 = l then p ik.1 else 0 := rfl

@[simp] lemma stack_apply {a : Type*} (A : s → Matrix a n ℝ) (k : a) (il : s × n) :
    stack A k il = A il.1 k il.2 := rfl

/-- The blocks `Kⁱ ∈ ℝ^{a×n}` of a stacked matrix `𝐊 = [K¹ ⋯ Kˢ] ∈ ℝ^{a×ns}`. -/
def unstack {a : Type*} (K : Matrix a (s × n) ℝ) : s → Matrix a n ℝ :=
  fun i => Matrix.of fun k l => K k (i, l)

@[simp] lemma stack_unstack {a : Type*} (K : Matrix a (s × n) ℝ) : stack (unstack K) = K := by
  ext k il; rfl

/-- `[A¹ ⋯ Aˢ] F_p = ∑ᵢ pⁱAⁱ`. -/
lemma stack_mul_Fp {a : Type*} (A : s → Matrix a n ℝ) (p : s → ℝ) :
    stack A * Fp p = lpv A p := by
  ext k l
  simp [lpv, mul_apply, Fintype.sum_prod_type, Matrix.sum_apply, mul_comm]

lemma Fp_mulVec (p : s → ℝ) (x : n → ℝ) : Fp p *ᵥ x = kron p x := by
  ext ⟨i, k⟩
  simp [kron, mulVec, dotProduct]

lemma lpv_mulVec {a : Type*} (A : s → Matrix a n ℝ) (p : s → ℝ) (x : n → ℝ) :
    lpv A p *ᵥ x = stack A *ᵥ kron p x := by
  rw [← stack_mul_Fp, ← mulVec_mulVec, Fp_mulVec]

lemma kron_add (p : s → ℝ) (x y : n → ℝ) : kron p (x + y) = kron p x + kron p y := by
  ext ik; simp [kron, mul_add]

lemma stack_add {a : Type*} (A B : s → Matrix a n ℝ) : stack (A + B) = stack A + stack B := by
  ext; simp

lemma mul_stack {a b : Type*} [Fintype a] (C : Matrix b a ℝ) (A : s → Matrix a n ℝ) :
    C * stack A = stack (fun i => C * A i) := by
  ext k il; simp [mul_apply]

lemma stack_injective {a : Type*} :
    Function.Injective (stack : (s → Matrix a n ℝ) → Matrix a (s × n) ℝ) := by
  intro A B h
  funext i
  ext k l
  exact congrFun (congrFun h k) (i, l)

/-- `‖p ⊗ x‖₂ = ‖p‖₂ ‖x‖₂`. -/
lemma vnorm_kron (p : s → ℝ) (x : n → ℝ) : vnorm (kron p x) = vnorm p * vnorm x := by
  have h : vnorm (kron p x) ^ 2 = (vnorm p * vnorm x) ^ 2 := by
    rw [mul_pow, vnorm_sq, vnorm_sq, vnorm_sq]
    simp only [kron, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  exact (pow_left_inj₀ (vnorm_nonneg _) (mul_nonneg (vnorm_nonneg p) (vnorm_nonneg x))
    two_ne_zero).mp h

/-- `‖F_p‖₂ ≤ ‖p‖₂`. -/
lemma norm_Fp_le (p : s → ℝ) : ‖(Fp p : Matrix (s × n) n ℝ)‖ ≤ vnorm p :=
  opNorm_le_of (vnorm_nonneg p) fun x => by rw [Fp_mulVec, vnorm_kron]

/-- `F_p F_pᵀ ⪯ ‖p‖₂² I`. -/
lemma Fp_mul_transpose_le (p : s → ℝ) :
    (Fp p : Matrix (s × n) n ℝ) * (Fp p)ᵀ ≤ (vnorm p ^ 2) • (1 : Matrix (s × n) (s × n) ℝ) :=
  mul_transpose_le_of_norm_le (norm_Fp_le p)

/-- `F_{a p + b q} = a F_p + b F_q`. -/
lemma Fp_affine (p q : s → ℝ) (a b : ℝ) :
    (Fp (a • p + b • q) : Matrix (s × n) n ℝ) = a • Fp p + b • Fp q := by
  ext ik l
  by_cases h : ik.2 = l <;> simp [h]

/-- On `ℙ`, `‖p‖₂ ≤ p̄` as soon as `‖𝗉ʲ‖₂ ≤ p̄` for every vertex. -/
lemma vnorm_le_of_mem_Pset {ι : Type*} {vert : ι → s → ℝ} {pbar : ℝ}
    (hpbar : ∀ j, vnorm (vert j) ≤ pbar) {p : s → ℝ} (hp : p ∈ Pset vert) : vnorm p ≤ pbar :=
  vnorm_le_of_mem_convexHull (by rintro _ ⟨j, rfl⟩; exact hpbar j) hp

/-! ## Signals of the experiments and data matrices -/

/-- The signals of the experiments on the LPV system (1): noise-free state `xᵒ`, input `u`,
scheduling `p` and measurement noise `v`; `w` (`ṽ` in the paper) is the measurement noise of the
second, instrumental experiment of Section 4.3, which uses the same input, scheduling signal and
initial condition, so that its noise-free state is again `xᵒ`. -/
structure Signals (n m s : Type*) where
  xo : ℕ → n → ℝ
  u : ℕ → m → ℝ
  p : ℕ → s → ℝ
  v : ℕ → n → ℝ
  w : ℕ → n → ℝ

/-- The noise-free state obeys the LPV dynamics (1), `xᵒ_{t+1} = 𝒜_o(p_t) xᵒ_t + B_o u_t`. -/
def IsTraj (Ao : s → Matrix n n ℝ) (Bo : Matrix n m ℝ) (D : Signals n m s) : Prop :=
  ∀ t, D.xo (t + 1) = lpv Ao (D.p t) *ᵥ D.xo t + Bo *ᵥ D.u t

/-- `[z₀ ⋯ z_{T-1}] ∈ ℝ^{a×T}`. -/
def dmat {a : Type*} (z : ℕ → a → ℝ) (T : ℕ) : Matrix a (Fin T) ℝ := Matrix.of fun k t => z t k

/-- `[p₀ ⊗ z₀ ⋯ p_{T-1} ⊗ z_{T-1}] ∈ ℝ^{ns×T}`. -/
def dmatP (p : ℕ → s → ℝ) (z : ℕ → n → ℝ) (T : ℕ) : Matrix (s × n) (Fin T) ℝ :=
  Matrix.of fun ik t => kron (p t) (z t) ik

/-- One-step shift `t ↦ z_{t+1}`. -/
def shift {a : Type*} (z : ℕ → a → ℝ) : ℕ → a → ℝ := fun t => z (t + 1)

/-- Normalized product `(1/T) A Bᵀ` of two data matrices with `T` columns. -/
def cov {a b : Type*} {T : ℕ} (A : Matrix a (Fin T) ℝ) (B : Matrix b (Fin T) ℝ) : Matrix a b ℝ :=
  (T : ℝ)⁻¹ • (A * Bᵀ)

namespace Signals

variable (D : Signals n m s) (T : ℕ)

/-- Measured state `x_t = xᵒ_t + v_t`. -/
def x : ℕ → n → ℝ := D.xo + D.v

/-- Measured state of the instrumental experiment, `xⁱᵛ_t = xᵒ_t + ṽ_t`. -/
def xiv : ℕ → n → ℝ := D.xo + D.w

/-- `U₀`, eq. (7a). -/
def U0 : Matrix m (Fin T) ℝ := dmat D.u T
/-- `X₀(p)`, eq. (7c). -/
def X0p : Matrix (s × n) (Fin T) ℝ := dmatP D.p D.x T
/-- `X₁`, eq. (7d). -/
def X1 : Matrix n (Fin T) ℝ := dmat (shift D.x) T
/-- `X⁰₀(p)`, eq. (8b). -/
def Xo0p : Matrix (s × n) (Fin T) ℝ := dmatP D.p D.xo T
/-- `X⁰₁`, eq. (8c). -/
def Xo1 : Matrix n (Fin T) ℝ := dmat (shift D.xo) T
/-- `V₀`, eq. (9). -/
def V0 : Matrix n (Fin T) ℝ := dmat D.v T
/-- `V₁`, eq. (9). -/
def V1 : Matrix n (Fin T) ℝ := dmat (shift D.v) T
/-- `V₀(p)`, eq. (9). -/
def V0p : Matrix (s × n) (Fin T) ℝ := dmatP D.p D.v T
/-- The instruments `Xⁱᵛ₀(p)`, eq. (34). -/
def Xiv0p : Matrix (s × n) (Fin T) ℝ := dmatP D.p D.xiv T
/-- `Ṽ₀(p)`, the noise of the instrumental experiment. -/
def Vt0p : Matrix (s × n) (Fin T) ℝ := dmatP D.p D.w T

/-- `Φ_p = [U₀; X₀(p)]`, eq. (11). -/
def Phi : Matrix (m ⊕ s × n) (Fin T) ℝ := fromRows (D.U0 T) (D.X0p T)
/-- The noise-free counterpart `Φ⁰_p = [U₀; X⁰₀(p)]`. -/
def Phio : Matrix (m ⊕ s × n) (Fin T) ℝ := fromRows (D.U0 T) (D.Xo0p T)
/-- The instrument matrix `Φⁱᵛ_p = [U₀; Xⁱᵛ₀(p)]`. -/
def Phiiv : Matrix (m ⊕ s × n) (Fin T) ℝ := fromRows (D.U0 T) (D.Xiv0p T)

/-- `X̄₁`, eq. (12). -/
def Xbar1 : Matrix n (m ⊕ s × n) ℝ := cov (D.X1 T) (D.Phi T)
/-- `X̄₀`, eq. (12). -/
def Xbar0 : Matrix (s × n) (m ⊕ s × n) ℝ := cov (D.X0p T) (D.Phi T)
/-- `Ū₀`, eq. (12). -/
def Ubar0 : Matrix m (m ⊕ s × n) ℝ := cov (D.U0 T) (D.Phi T)
/-- The sample covariance `Σ_p`, eq. (15). -/
def Sigma : Matrix (m ⊕ s × n) (m ⊕ s × n) ℝ := cov (D.Phi T) (D.Phi T)

/-- Noise-free `X̄⁰₁`. -/
def Xobar1 : Matrix n (m ⊕ s × n) ℝ := cov (D.Xo1 T) (D.Phio T)
/-- Noise-free `X̄⁰₀`. -/
def Xobar0 : Matrix (s × n) (m ⊕ s × n) ℝ := cov (D.Xo0p T) (D.Phio T)
/-- Noise-free `Ū₀`. -/
def Uobar0 : Matrix m (m ⊕ s × n) ℝ := cov (D.U0 T) (D.Phio T)
/-- Noise-free `Σ⁰_p`. -/
def Sigmao : Matrix (m ⊕ s × n) (m ⊕ s × n) ℝ := cov (D.Phio T) (D.Phio T)

/-- `X̄ⁱᵛ₀`, eq. (36). -/
def Xiv0 : Matrix (s × n) (m ⊕ s × n) ℝ := cov (D.X0p T) (D.Phiiv T)
/-- `X̄ⁱᵛ₁`, eq. (36). -/
def Xiv1 : Matrix n (m ⊕ s × n) ℝ := cov (D.X1 T) (D.Phiiv T)
/-- `Ūⁱᵛ₀`. -/
def Uiv : Matrix m (m ⊕ s × n) ℝ := cov (D.U0 T) (D.Phiiv T)
/-- `Σⁱᵛ_p = Φ_p (Φⁱᵛ_p)ᵀ / T`. -/
def Sigiv : Matrix (m ⊕ s × n) (m ⊕ s × n) ℝ := cov (D.Phi T) (D.Phiiv T)
/-- The sample covariance of the instruments `R = Φⁱᵛ_p (Φⁱᵛ_p)ᵀ / T` (Section 5). -/
def Riv : Matrix (m ⊕ s × n) (m ⊕ s × n) ℝ := cov (D.Phiiv T) (D.Phiiv T)

/-- `W₀ = 𝐀_o V₀(p) - V₁` (depends on the unknown `𝐀_o`). -/
def W0 (Ao : s → Matrix n n ℝ) : Matrix n (Fin T) ℝ := stack Ao * D.V0p T - D.V1 T
/-- `W̄₀ = 𝐀_o V̄₀ - V̄₁` (Proposition 1). -/
def Wbar0 (Ao : s → Matrix n n ℝ) : Matrix n (m ⊕ s × n) ℝ := cov (D.W0 T Ao) (D.Phi T)
/-- The noise-induced term `W̄ⁱᵛ₀ = (𝐀_o V₀(p) - V₁)(Φⁱᵛ_p)ᵀ / T` of eq. (38). -/
def Wiv (Ao : s → Matrix n n ℝ) : Matrix n (m ⊕ s × n) ℝ := cov (D.W0 T Ao) (D.Phiiv T)

end Signals

/-! ## Algebra of the data matrices -/

section cov

variable {a b c : Type*} [Fintype a] {T : ℕ}

lemma cov_fromRows_left {a' : Type*} (A : Matrix a (Fin T) ℝ) (A' : Matrix a' (Fin T) ℝ)
    (C : Matrix b (Fin T) ℝ) : cov (fromRows A A') C = fromRows (cov A C) (cov A' C) := by
  ext (i | i) j <;> simp [cov, fromRows_mul]

lemma cov_sub_left (A A' : Matrix c (Fin T) ℝ) (C : Matrix b (Fin T) ℝ) :
    cov (A - A') C = cov A C - cov A' C := by
  simp [cov, Matrix.sub_mul, smul_sub]

lemma cov_add_left (A A' : Matrix c (Fin T) ℝ) (C : Matrix b (Fin T) ℝ) :
    cov (A + A') C = cov A C + cov A' C := by
  simp [cov, Matrix.add_mul, smul_add]

lemma cov_mul_left (M : Matrix c a ℝ) (A : Matrix a (Fin T) ℝ) (C : Matrix b (Fin T) ℝ) :
    cov (M * A) C = M * cov A C := by
  simp [cov, Matrix.mul_assoc, Matrix.mul_smul]

lemma cov_transpose (A : Matrix c (Fin T) ℝ) (C : Matrix b (Fin T) ℝ) :
    (cov A C)ᵀ = cov C A := by
  simp [cov, transpose_mul]

end cov

lemma mul_dmat {a b : Type*} [Fintype a] (A : Matrix b a ℝ) (z : ℕ → a → ℝ) (T : ℕ) :
    A * dmat z T = dmat (fun t => A *ᵥ z t) T := by
  ext k t
  simp [dmat, mul_apply, mulVec, dotProduct]

lemma mul_dmatP {b : Type*} (A : Matrix b (s × n) ℝ) (p : ℕ → s → ℝ) (z : ℕ → n → ℝ)
    (T : ℕ) : A * dmatP p z T = dmat (fun t => A *ᵥ kron (p t) (z t)) T := by
  ext k t
  simp [dmat, dmatP, mul_apply, mulVec, dotProduct]

variable {Ao : s → Matrix n n ℝ} {Bo : Matrix n m ℝ} {D : Signals n m s}

/-- The noise-free data equation, `X⁰₁ = 𝐀_o X⁰₀(p) + B_o U₀`. -/
lemma data_eq_nf (hsys : IsTraj Ao Bo D) (T : ℕ) :
    D.Xo1 T = stack Ao * D.Xo0p T + Bo * D.U0 T := by
  rw [Signals.Xo1, Signals.Xo0p, Signals.U0, mul_dmatP, mul_dmat]
  ext k t
  have h := congrFun (hsys t) k
  rw [lpv_mulVec] at h
  simp only [dmat, shift, of_apply, Matrix.add_apply]
  rw [h, Pi.add_apply]

/-- The data equation (10), `X₁ = 𝐀_o X₀(p) + B_o U₀ - (𝐀_o V₀(p) - V₁)`. -/
lemma data_eq (hsys : IsTraj Ao Bo D) (T : ℕ) :
    D.X1 T = stack Ao * D.X0p T + Bo * D.U0 T - D.W0 T Ao := by
  rw [Signals.W0, Signals.X1, Signals.X0p, Signals.U0, Signals.V0p, Signals.V1, mul_dmatP,
    mul_dmatP, mul_dmat]
  ext k t
  have h := congrFun (hsys t) k
  rw [lpv_mulVec] at h
  simp only [Signals.x, dmat, shift, of_apply, Matrix.add_apply, Matrix.sub_apply, Pi.add_apply,
    kron_add, mulVec_add]
  rw [h, Pi.add_apply]
  ring

/-- `X₁ = [B_o 𝐀_o] Φ_p - W₀`. -/
lemma data_eq_Phi (hsys : IsTraj Ao Bo D) (T : ℕ) :
    D.X1 T = fromCols Bo (stack Ao) * D.Phi T - D.W0 T Ao := by
  rw [data_eq hsys, Signals.Phi, fromCols_mul_fromRows, add_comm (Bo * D.U0 T)]

/-- `X⁰₁ = [B_o 𝐀_o] Φ⁰_p`. -/
lemma data_eq_Phio (hsys : IsTraj Ao Bo D) (T : ℕ) :
    D.Xo1 T = fromCols Bo (stack Ao) * D.Phio T := by
  rw [data_eq_nf hsys, Signals.Phio, fromCols_mul_fromRows, add_comm (Bo * D.U0 T)]

lemma Sigma_eq (D : Signals n m s) (T : ℕ) : D.Sigma T = fromRows (D.Ubar0 T) (D.Xbar0 T) :=
  cov_fromRows_left _ _ _

lemma Sigmao_eq (D : Signals n m s) (T : ℕ) :
    D.Sigmao T = fromRows (D.Uobar0 T) (D.Xobar0 T) :=
  cov_fromRows_left _ _ _

lemma Sigiv_eq (D : Signals n m s) (T : ℕ) : D.Sigiv T = fromRows (D.Uiv T) (D.Xiv0 T) :=
  cov_fromRows_left _ _ _

/-- Eq. (14): `X̄₁ = 𝐀_o X̄₀ + B_o Ū₀ - W̄₀ = [B_o 𝐀_o] Σ_p - W̄₀`. -/
lemma Xbar1_eq (hsys : IsTraj Ao Bo D) (T : ℕ) :
    D.Xbar1 T = fromCols Bo (stack Ao) * D.Sigma T - D.Wbar0 T Ao := by
  rw [Signals.Xbar1, data_eq_Phi hsys, cov_sub_left, cov_mul_left]
  rfl

/-- The noise-free version of (14): `X̄⁰₁ = [B_o 𝐀_o] Σ⁰_p`. -/
lemma Xobar1_eq (hsys : IsTraj Ao Bo D) (T : ℕ) :
    D.Xobar1 T = fromCols Bo (stack Ao) * D.Sigmao T := by
  rw [Signals.Xobar1, data_eq_Phio hsys, cov_mul_left]
  rfl

/-- `X̄ⁱᵛ₁ = [B_o 𝐀_o] Σⁱᵛ_p - W̄ⁱᵛ₀` (proof of eq. (38)). -/
lemma Xiv1_eq (hsys : IsTraj Ao Bo D) (T : ℕ) :
    D.Xiv1 T = fromCols Bo (stack Ao) * D.Sigiv T - D.Wiv T Ao := by
  rw [Signals.Xiv1, data_eq_Phi hsys, cov_sub_left, cov_mul_left]
  rfl

/-- `X̄⁰₁ 𝐐 = B_o Ū₀ 𝐐 + 𝐀_o X̄⁰₀ 𝐐` (noise-free data). -/
lemma Xobar1_mul (hsys : IsTraj Ao Bo D) (T : ℕ) {c : Type*} (Q : Matrix (m ⊕ s × n) c ℝ) :
    D.Xobar1 T * Q = Bo * (D.Uobar0 T * Q) + stack Ao * (D.Xobar0 T * Q) := by
  rw [Xobar1_eq hsys, Sigmao_eq, Matrix.mul_assoc, fromRows_mul, fromCols_mul_fromRows]

/-- `(X̄₁ + W̄₀) 𝐆 = B_o Ū₀ 𝐆 + 𝐀_o X̄₀ 𝐆`. -/
lemma Xbar1_add_Wbar0_mul (hsys : IsTraj Ao Bo D) (T : ℕ) {c : Type*}
    (Q : Matrix (m ⊕ s × n) c ℝ) :
    (D.Xbar1 T + D.Wbar0 T Ao) * Q = Bo * (D.Ubar0 T * Q) + stack Ao * (D.Xbar0 T * Q) := by
  rw [Xbar1_eq hsys, sub_add_cancel, Sigma_eq, Matrix.mul_assoc, fromRows_mul,
    fromCols_mul_fromRows]

/-- `(X̄ⁱᵛ₁ + W̄ⁱᵛ₀) 𝐐 = B_o Ūⁱᵛ₀ 𝐐 + 𝐀_o X̄ⁱᵛ₀ 𝐐`. -/
lemma Xiv1_add_Wiv_mul (hsys : IsTraj Ao Bo D) (T : ℕ) {c : Type*}
    (Q : Matrix (m ⊕ s × n) c ℝ) :
    (D.Xiv1 T + D.Wiv T Ao) * Q = Bo * (D.Uiv T * Q) + stack Ao * (D.Xiv0 T * Q) := by
  rw [Xiv1_eq hsys, sub_add_cancel, Sigiv_eq, Matrix.mul_assoc, fromRows_mul,
    fromCols_mul_fromRows]

/-- Eq. (38): if `X̄ⁱᵛ₀ 𝐐_x = 𝐏` (a constraint of the SDP (37)) and `𝐊_x = Ūⁱᵛ₀ 𝐐_x 𝐏⁻¹`, the true
closed-loop matrix is `𝐀_o + B_o 𝐊_x = (X̄ⁱᵛ₁ + W̄ⁱᵛ₀) 𝐐_x 𝐏⁻¹`. -/
lemma closedLoop_iv (hsys : IsTraj Ao Bo D) (T : ℕ) {P : Matrix (s × n) (s × n) ℝ}
    {Qx : Matrix (m ⊕ s × n) (s × n) ℝ} (hP : P.PosDef) (hQ : D.Xiv0 T * Qx = P) :
    stack Ao + Bo * (D.Uiv T * Qx * P⁻¹) = (D.Xiv1 T + D.Wiv T Ao) * Qx * P⁻¹ := by
  have h1 : D.Xiv1 T + D.Wiv T Ao = Bo * D.Uiv T + stack Ao * D.Xiv0 T := by
    rw [Xiv1_eq hsys, sub_add_cancel, Sigiv_eq, fromCols_mul_fromRows]
  have h2 : stack Ao * D.Xiv0 T * Qx * P⁻¹ = stack Ao := by
    rw [Matrix.mul_assoc (stack Ao), hQ, Matrix.mul_assoc, hP.self_mul_inv, Matrix.mul_one]
  rw [h1, Matrix.add_mul, Matrix.add_mul, h2, Matrix.mul_assoc Bo, Matrix.mul_assoc Bo]
  abel

/-! ## The synthesis SDPs (31) and (37) -/

/-- The matrix of the LMI (28)/(29) at the scheduling point `p`,
`[𝐏, (p ⊗ Iₙ) X₁ 𝐐_x; ⋆, 𝐏]`. -/
def LMI29 (X1 : Matrix n (m ⊕ s × n) ℝ) (P : Matrix (s × n) (s × n) ℝ)
    (Qx : Matrix (m ⊕ s × n) (s × n) ℝ) (p : s → ℝ) :
    Matrix ((s × n) ⊕ (s × n)) ((s × n) ⊕ (s × n)) ℝ :=
  fromBlocks P (Fp p * X1 * Qx) (Fp p * X1 * Qx)ᵀ P

/-- The constraints of the SDP (31) (with `(X₁, X₀) = (X̄⁰₁, X̄⁰₀)`) and of the SDP (37)
(with `(X₁, X₀) = (X̄ⁱᵛ₁, X̄ⁱᵛ₀)`): `X₀ 𝐐_x = 𝐏`, `X₀ 𝐐_r = 0` and the LMIs (29) at all vertices. -/
def SDPFeasible {ι : Type*} (vert : ι → s → ℝ) (X1 : Matrix n (m ⊕ s × n) ℝ)
    (X0 : Matrix (s × n) (m ⊕ s × n) ℝ) (Qx Qr : Matrix (m ⊕ s × n) (s × n) ℝ)
    (P : Matrix (s × n) (s × n) ℝ) : Prop :=
  X0 * Qx = P ∧ X0 * Qr = 0 ∧ ∀ j, (LMI29 X1 P Qx (vert j)).PosDef

/-- The cost `‖X₁ 𝐐_x - 𝐀_M 𝐏‖ + ‖X₁ 𝐐_r - 𝐁_M 𝐏‖` of the SDPs (31) and (37), for a norm `nrm`. -/
def SDPCost (nrm : Matrix n (s × n) ℝ → ℝ) (AM BM : s → Matrix n n ℝ)
    (X1 : Matrix n (m ⊕ s × n) ℝ) (Qx Qr : Matrix (m ⊕ s × n) (s × n) ℝ)
    (P : Matrix (s × n) (s × n) ℝ) : ℝ :=
  nrm (X1 * Qx - stack AM * P) + nrm (X1 * Qr - stack BM * P)

lemma kron_ne_zero {p : s → ℝ} {x : n → ℝ} (hp : p ≠ 0) (hx : x ≠ 0) : kron p x ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  intro h
  have h' := congrFun h (i, k)
  simp only [kron, Pi.zero_apply, mul_eq_zero] at h' hi hk
  rcases h' with h' | h'
  · exact hi h'
  · exact hk h'

/-! ## Lyapunov function and stability certificate -/

/-- The biquadratic Lyapunov function (22), `𝒱(x,p) = xᵀ F_pᵀ 𝐏⁻¹ F_p x`; equivalently (21),
`𝒫(p) = ∑ᵢⱼ pⁱ pʲ Pⁱʲ` where `Pⁱʲ` are the `n × n` blocks of `𝐏⁻¹`. -/
def lyapV (P : Matrix (s × n) (s × n) ℝ) (x : n → ℝ) (p : s → ℝ) : ℝ :=
  (Fp p *ᵥ x) ⬝ᵥ (P⁻¹ *ᵥ (Fp p *ᵥ x))

/-- Closed-loop stability in the sense of Proposition 2: for the LPV closed loop
`x_{t+1} = 𝒜 F_{p_t} x_t` (with `𝒜 ∈ ℝ^{n×ns}`), `𝒱(x,p) = xᵀF_pᵀ𝐏⁻¹F_px` is positive and strictly
decreasing, `𝒱(x,p) - 𝒱(x⁺,p⁺) > 0`, for all `x ≠ 0` and all `p, p⁺` in the scheduling set. -/
structure IsBiquadLyapunov (S : Set (s → ℝ)) (P : Matrix (s × n) (s × n) ℝ)
    (Acl : Matrix n (s × n) ℝ) : Prop where
  posDef : P.PosDef
  pos : ∀ x : n → ℝ, x ≠ 0 → ∀ p ∈ S, 0 < lyapV P x p
  decrease : ∀ x : n → ℝ, x ≠ 0 → ∀ p ∈ S, ∀ p' ∈ S,
    lyapV P ((Acl * Fp p) *ᵥ x) p' < lyapV P x p

/-! ## Persistency of excitation -/

/-- Assumption 3 (persistency of excitation): `Φ` has full row rank. -/
def PE {r : Type*} [Fintype r] {T : ℕ} (Φ : Matrix r (Fin T) ℝ) : Prop :=
  Φ.rank = Fintype.card r

lemma isUnit_of_rank_eq_card {r : Type*} [Fintype r] [DecidableEq r] {A : Matrix r r ℝ}
    (h : A.rank = Fintype.card r) : IsUnit A := by
  rw [← mulVec_surjective_iff_isUnit]
  have hr : LinearMap.range A.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card]
    exact h
  intro y
  have hy : y ∈ LinearMap.range A.mulVecLin := by rw [hr]; trivial
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, by simpa using hx⟩

/-- Under Assumption 3, `Φ Φᵀ / T ≻ 0`. -/
lemma PE.cov_posDef {r : Type*} [Fintype r] [DecidableEq r] {T : ℕ} {Φ : Matrix r (Fin T) ℝ}
    (h : PE Φ) (hT : 0 < T) : (cov Φ Φ).PosDef := by
  have h1 : (Φ * Φᵀ).rank = Fintype.card r := by rw [rank_self_mul_transpose]; exact h
  have h3 : (Φ * Φᵀ).PosDef :=
    (posSemidef_mul_transpose_self Φ).posDef_iff_isUnit.mpr (isUnit_of_rank_eq_card h1)
  exact h3.smul (inv_pos.mpr (Nat.cast_pos.mpr hT))

/-! ## Model-reference matching -/

/-- The model-based matching conditions (19): `Aⁱ_o + B_o Kⁱ_x = Aⁱ_M` and `B_o Kⁱ_r = Bⁱ_M`. -/
def Matching (Ao : s → Matrix n n ℝ) (Bo : Matrix n m ℝ) (AM BM : s → Matrix n n ℝ)
    (Kx Kr : s → Matrix m n ℝ) : Prop :=
  ∀ i, Ao i + Bo * Kx i = AM i ∧ Bo * Kr i = BM i

/-- The matching conditions (19) in stacked form, `𝐀_o + B_o 𝐊_x = 𝐀_M`, `B_o 𝐊_r = 𝐁_M`. -/
lemma matching_iff_stack {AM BM : s → Matrix n n ℝ} {Kx Kr : s → Matrix m n ℝ} :
    Matching Ao Bo AM BM Kx Kr ↔
      stack Ao + Bo * stack Kx = stack AM ∧ Bo * stack Kr = stack BM := by
  have e1 : stack Ao + Bo * stack Kx = stack (fun i => Ao i + Bo * Kx i) := by
    rw [mul_stack, ← stack_add]; rfl
  rw [e1, mul_stack, stack_injective.eq_iff, stack_injective.eq_iff, Matching]
  constructor
  · intro h; exact ⟨funext fun i => (h i).1, funext fun i => (h i).2⟩
  · rintro ⟨h1, h2⟩ i; exact ⟨congrFun h1 i, congrFun h2 i⟩

end

end LPVMRC
