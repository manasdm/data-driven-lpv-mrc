import LPVMRC.Whitening
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic

/-!
# Proposition 6 — data-driven noise bound for Gaussian noise

Paper, Section 5.2 and Appendix B. Let `p̄ᵢ ≥ maxⱼ |𝗉ʲᵢ|` (so that `|pⁱ| ≤ p̄ᵢ` on `ℙ`) and
`p̄ = (∑ᵢ p̄ᵢ²)^{1/2}`. Under Assumption 1.IV (`v_t` i.i.d. `𝒩(0, σ_v²Iₙ)`, independent of the input,
initial state, scheduling signal and of the noise of the instrumental experiment), with `Φⁱᵛ_p` of
full row rank and `δ ∈ (0,1)`, with probability at least `1 - δ` the whitened noise-induced term
`W̃ = W̄ⁱᵛ₀S⁻¹` satisfies Assumption 4, `W̃W̃ᵀ ⪯ γ_δIₙ`, with

  `γ_δ = (σ_v²/T)κ_δ²(α̂p̄ + 1)²`,  `κ_δ = √n + √(m+ns) + √(2 ln(2(s+1)/δ))`,                (43)

for any `α̂ ≥ ‖𝐀_o‖₂` (`proposition6`, with `gammaDelta` and `kappaDelta`). The proof (Appendix B)
gives, on the same event, `‖W̃‖₂ ≤ ν_δ(‖𝐀_o‖₂p̄ + 1)` with `ν_δ = σ_vκ_δ/√T` (`proposition6_norm`,
`nuDelta`), which is also the bound used for the data-based bound (44) (`BoundAo.lean`).

## What is proved and what is assumed

As in the paper, the probability is computed conditionally on the input, the initial state, the
scheduling signal and the instruments: these are fixed (`D₀`), and only the measurement noise `v`
of the first experiment is random. The proof of Appendix B is formalized in full:

* `√T W̃ = 𝐀_oV₀(p)Ψ - V₁Ψ` (`whitened_eq`), and the `i`-th block row of `V₀(p)` is
  `V₀Δᵢ`, `Δᵢ = diag(pⁱ₀, …, pⁱ_{T-1})` (`blockRow_V0p_mul`), so that, with (B.1),
  `√T‖W̃‖₂ ≤ ‖𝐀_o‖₂(∑ᵢ‖V₀ΔᵢΨ‖₂²)^{1/2} + ‖V₁Ψ‖₂` (`norm_le_blockRows`);
* `V₀ = σ_vG₀`, `V₁ = σ_vG₁`, where `G₀`, `G₁` are `n × T` matrices with i.i.d. standard Gaussian
  entries (`isStdGaussianMatrix_G0`, `isStdGaussianMatrix_G1`), and `‖ΔᵢΨ‖₂ ≤ p̄ᵢ`, `‖Ψ‖₂ ≤ 1`;
* the property of Gaussian matrices (B.2), for a fixed `Θ` with `m+ns` columns,
  `‖GΘ‖₂ ≤ (√n + √(m+ns) + t)‖Θ‖₂` with probability at least `1 - 2exp(-t²/2)`, is `gauss_mul_le`
  (`V = σ_vG`). Each `Θ` is factored as `Θ = Θ₀(Θ₀ᵀΘ)` with `Θ₀ᵀΘ₀ = I` and `k ≤ m+ns` columns
  (`exists_isometry_factor`), which gives `‖GΘ‖₂ ≤ ‖GΘ₀‖₂‖Θ‖₂`; it is applied to `Θ = Ψ` and
  `Θ = ΔᵢΨ`, as in the paper;
* the choice `t = (2 ln(2(s+1)/δ))^{1/2}` and the union bound over the `s + 1` events.

**Assumed** (hypothesis `hvers`): the Gaussian-matrix bound `GaussMatrixBound` — for an `n × T`
matrix `G` with i.i.d. standard Gaussian entries and every fixed `Θ₀ ∈ ℝ^{T×k}` with `Θ₀ᵀΘ₀ = I`,
`ℙ(‖GΘ₀‖₂ > √n + √k + t) ≤ 2exp(-t²/2)`, `t ≥ 0`. This is Vershynin (2012, Corollary 5.35), cited
in Appendix B, for the `n × k` matrix `GΘ₀`, which has i.i.d. standard Gaussian entries by the
rotation invariance of the standard Gaussian distribution. Assumption 1.IV is stated as
`IsStdGaussianIID` for the normalized noise `g = v/σ_v`.

The conclusions are stated as "the probability of the complementary event is at most `δ`" (outer
measure, so no measurability side conditions are needed).
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace LPVMRC

noncomputable section

/-! ## Linear algebra -/

section linalg

/-- A matrix with orthonormal columns has spectral norm at most one. -/
lemma norm_le_one_of_isometry {τ k : Type*} [Fintype τ] [Fintype k] [DecidableEq τ]
    [DecidableEq k] {Θ : Matrix τ k ℝ} (hΘ : Θᵀ * Θ = 1) : ‖Θ‖ ≤ 1 := by
  refine opNorm_le_of zero_le_one fun x => ?_
  have h : vnorm (Θ *ᵥ x) ^ 2 = vnorm x ^ 2 := by
    rw [vnorm_sq, vnorm_sq]
    have := quad_congr' Θ 1 x
    rw [Matrix.mul_one, hΘ, one_mulVec, one_mulVec] at this
    exact this.symm
  rw [one_mul]
  exact le_of_eq ((pow_left_inj₀ (vnorm_nonneg _) (vnorm_nonneg _) two_ne_zero).mp h)

/-- Every `M ∈ ℝ^{τ×r}` factors through a matrix with orthonormal columns: `M = Θ(ΘᵀM)` with
`Θ ∈ ℝ^{τ×k}`, `ΘᵀΘ = I` and `k ≤ r` (the columns of `Θ` are an orthonormal basis of the range of
`M`). -/
lemma exists_isometry_factor {τ r : Type*} [Fintype τ] [DecidableEq τ] [Fintype r]
    (M : Matrix τ r ℝ) :
    ∃ (k : ℕ) (Θ : Matrix τ (Fin k) ℝ), k ≤ Fintype.card r ∧ Θᵀ * Θ = 1 ∧ Θ * (Θᵀ * M) = M := by
  classical
  let c : r → EuclideanSpace ℝ τ := fun j => WithLp.toLp 2 (fun t => M t j)
  let V : Submodule ℝ (EuclideanSpace ℝ τ) := Submodule.span ℝ (Set.range c)
  let b := stdOrthonormalBasis ℝ V
  refine ⟨Module.finrank ℝ V, Matrix.of fun t i => WithLp.ofLp ((b i : V) : EuclideanSpace ℝ τ) t,
    finrank_range_le_card (R := ℝ) c, ?_, ?_⟩
  · ext i j
    have h := (orthonormal_iff_ite.mp b.orthonormal) i j
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [mul_apply, transpose_apply, one_apply, of_apply]
    rw [← h]
    simp only [dotProduct, star_trivial]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  · ext t j
    have hmem : c j ∈ V := Submodule.subset_span ⟨j, rfl⟩
    set x : V := ⟨c j, hmem⟩ with hxdef
    have hx : (x : EuclideanSpace ℝ τ) = c j := rfl
    -- the expansion of the `j`-th column of `M` in the orthonormal basis `b` of `V`
    have h := congrArg (fun y : V => WithLp.ofLp (y : EuclideanSpace ℝ τ) t) (b.sum_repr' x)
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_inner,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Pi.star_apply, dotProduct, hx, c,
      WithLp.ofLp_toLp] at h
    rw [← h]
    simp only [mul_apply, transpose_apply, of_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t' _ => ?_
    ring

/-- The `i`-th block row `Mᵢ ∈ ℝ^{n×r}` of `M ∈ ℝ^{ns×r}`. -/
def blockRow {s n r : Type*} (M : Matrix (s × n) r ℝ) (i : s) : Matrix n r ℝ :=
  Matrix.of fun k j => M (i, k) j

/-- `‖M‖₂ ≤ (∑ᵢ ‖Mᵢ‖₂²)^{1/2}` for the block rows `Mᵢ` of `M`. -/
lemma norm_le_blockRows {s n r : Type*} [Fintype s] [Fintype n] [Fintype r] [DecidableEq s]
    [DecidableEq n] [DecidableEq r] (M : Matrix (s × n) r ℝ) :
    ‖M‖ ≤ √(∑ i, ‖blockRow M i‖ ^ 2) := by
  refine opNorm_le_of (Real.sqrt_nonneg _) fun x => ?_
  have h : vnorm (M *ᵥ x) ^ 2 = ∑ i, vnorm (blockRow M i *ᵥ x) ^ 2 := by
    simp only [vnorm_sq, dotProduct, Fintype.sum_prod_type]
    rfl
  have h2 : vnorm (M *ᵥ x) ^ 2 ≤ (√(∑ i, ‖blockRow M i‖ ^ 2) * vnorm x) ^ 2 := by
    rw [h, mul_pow, Real.sq_sqrt (by positivity), Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    calc vnorm (blockRow M i *ᵥ x) ^ 2 ≤ (‖blockRow M i‖ * vnorm x) ^ 2 :=
          pow_le_pow_left₀ (vnorm_nonneg _) (vnorm_mulVec_le _ _) 2
      _ = ‖blockRow M i‖ ^ 2 * vnorm x ^ 2 := mul_pow _ _ _
  exact (pow_le_pow_iff_left₀ (vnorm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (vnorm_nonneg _)) two_ne_zero).mp h2

/-- `‖diag(d)‖₂ ≤ c` if `|dₜ| ≤ c` for all `t`. -/
lemma norm_diagonal_le {τ : Type*} [Fintype τ] [DecidableEq τ] (d : τ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ t, |d t| ≤ c) : ‖(diagonal d : Matrix τ τ ℝ)‖ ≤ c := by
  refine opNorm_le_of hc fun x => ?_
  have h : vnorm (diagonal d *ᵥ x) ^ 2 ≤ (c * vnorm x) ^ 2 := by
    rw [mul_pow, vnorm_sq, vnorm_sq]
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    have hd2 : d t ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hd t) 2
    nlinarith [sq_nonneg (x t)]
  exact (pow_le_pow_iff_left₀ (vnorm_nonneg _) (mul_nonneg hc (vnorm_nonneg _)) two_ne_zero).mp h

end linalg

variable {n m s : Type*} [Fintype n] [Fintype m] [Fintype s]
  [DecidableEq n] [DecidableEq m] [DecidableEq s]

/-- On `ℙ`, `|pⁱ| ≤ p̄ᵢ` as soon as `|𝗉ʲᵢ| ≤ p̄ᵢ` for every vertex. -/
lemma abs_le_of_mem_Pset {ι : Type*} {vert : ι → s → ℝ} {pb : s → ℝ}
    (hpb : ∀ j i, |vert j i| ≤ pb i) {p : s → ℝ} (hp : p ∈ Pset vert) (i : s) : |p i| ≤ pb i := by
  have hconv : Convex ℝ {p : s → ℝ | ∀ i, |p i| ≤ pb i} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    intro i
    calc |(a • p + b • q) i| = |a * p i + b * q i| := by simp
      _ ≤ |a * p i| + |b * q i| := abs_add_le _ _
      _ = a * |p i| + b * |q i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * pb i + b * pb i := by gcongr <;> [exact hp i; exact hq i]
      _ = pb i := by rw [← add_mul, hab, one_mul]
  exact convexHull_min (by rintro _ ⟨j, rfl⟩; exact hpb j) hconv hp i

/-- The `i`-th block row of `V₀(p)Ψ` is `V₀ΔᵢΨ`, `Δᵢ = diag(pⁱ₀, …, pⁱ_{T-1})`. -/
lemma blockRow_V0p_mul {r : Type*} [Fintype r] (D : Signals n m s) (T : ℕ)
    (Ψ : Matrix (Fin T) r ℝ) (i : s) :
    blockRow (D.V0p T * Ψ) i = D.V0 T * (diagonal (fun t : Fin T => D.p t i) * Ψ) := by
  ext k j
  simp only [blockRow, of_apply, mul_apply, Signals.V0p, Signals.V0, dmatP, dmat, kron,
    diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun t _ => by ring

/-! ## Gaussian noise -/

/-- Assumption 1.IV, for the normalized noise entries `g_{τ,k} = v_{τ,k}/σ_v`: an i.i.d. family of
standard Gaussian random variables. -/
def IsStdGaussianIID {Ω κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (g : κ → Ω → ℝ) :
    Prop :=
  (∀ k, Measurable (g k)) ∧ iIndepFun g μ ∧ ∀ k, μ.map (g k) = gaussianReal 0 1

/-- A random `d × τ` matrix with i.i.d. standard Gaussian entries. -/
def IsStdGaussianMatrix {Ω d τ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : Ω → Matrix d τ ℝ) : Prop :=
  IsStdGaussianIID μ (fun (kt : d × τ) ω => G ω kt.1 kt.2)

/-- The Gaussian-matrix bound (Vershynin 2012, Corollary 5.35, applied to `GΘ`, which has i.i.d.
standard Gaussian entries by rotation invariance): for every fixed `Θ ∈ ℝ^{τ×k}` with `ΘᵀΘ = I` and
`t ≥ 0`, `ℙ(‖GΘ‖₂ > √d + √k + t) ≤ 2exp(-t²/2)`. Used as an **assumption**. -/
def GaussMatrixBound {Ω d τ : Type*} [MeasurableSpace Ω] [Fintype d] [Fintype τ]
    [DecidableEq τ] (μ : Measure Ω) (G : Ω → Matrix d τ ℝ) : Prop :=
  ∀ (k : ℕ) (Θ : Matrix τ (Fin k) ℝ), Θᵀ * Θ = 1 → ∀ t : ℝ, 0 ≤ t →
    μ {ω | √(Fintype.card d : ℝ) + √(k : ℝ) + t < ‖G ω * Θ‖} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / 2))

/-- For a fixed `M ∈ ℝ^{τ×r}` with `‖M‖₂ ≤ a`: `ℙ(‖GM‖₂ > (√d + √r + t)a) ≤ 2exp(-t²/2)`. -/
lemma gauss_mul_le {Ω d τ r : Type*} [MeasurableSpace Ω] [Fintype d] [Fintype τ] [Fintype r]
    [DecidableEq d] [DecidableEq τ] [DecidableEq r] {μ : Measure Ω} {G : Ω → Matrix d τ ℝ}
    (hG : GaussMatrixBound μ G) (M : Matrix τ r ℝ) {a t : ℝ} (hM : ‖M‖ ≤ a) (ht : 0 ≤ t) :
    μ {ω | (√(Fintype.card d : ℝ) + √(Fintype.card r : ℝ) + t) * a < ‖G ω * M‖} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / 2)) := by
  obtain ⟨k, Θ, hk, hΘ, hfac⟩ := exists_isometry_factor M
  refine le_trans (measure_mono fun ω hω => ?_) (hG k Θ hΘ t ht)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hlt
  have hle := not_lt.mp hlt
  have ha : 0 ≤ a := (norm_nonneg _).trans hM
  have hΘM : ‖Θᵀ * M‖ ≤ a :=
    calc ‖Θᵀ * M‖ ≤ ‖Θᵀ‖ * ‖M‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * a := mul_le_mul (by rw [norm_transpose]; exact norm_le_one_of_isometry hΘ) hM
          (norm_nonneg _) zero_le_one
      _ = a := one_mul a
  have hk' : √(k : ℝ) ≤ √(Fintype.card r : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hk)
  have : ‖G ω * M‖ ≤ (√(Fintype.card d : ℝ) + √(Fintype.card r : ℝ) + t) * a :=
    calc ‖G ω * M‖ = ‖G ω * Θ * (Θᵀ * M)‖ := by rw [Matrix.mul_assoc, hfac]
      _ ≤ ‖G ω * Θ‖ * ‖Θᵀ * M‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (√(Fintype.card d : ℝ) + √(k : ℝ) + t) * a :=
          mul_le_mul hle hΘM (norm_nonneg _) (by positivity)
      _ ≤ (√(Fintype.card d : ℝ) + √(Fintype.card r : ℝ) + t) * a := by gcongr
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : ℕ}

/-- `G₀ = V₀/σ_v = [g₀ ⋯ g_{T-1}]`. -/
def G0 (g : Fin (T + 1) × n → Ω → ℝ) (ω : Ω) : Matrix n (Fin T) ℝ :=
  Matrix.of fun k t => g (t.castSucc, k) ω

/-- `G₁ = V₁/σ_v = [g₁ ⋯ g_T]`. -/
def G1 (g : Fin (T + 1) × n → Ω → ℝ) (ω : Ω) : Matrix n (Fin T) ℝ :=
  Matrix.of fun k t => g (t.succ, k) ω

lemma isStdGaussianMatrix_G0 {g : Fin (T + 1) × n → Ω → ℝ} (hg : IsStdGaussianIID μ g) :
    IsStdGaussianMatrix μ (G0 g) := by
  obtain ⟨hm, hind, hdist⟩ := hg
  refine ⟨fun kt => hm _, ?_, fun kt => hdist _⟩
  have hinj : Function.Injective (fun kt : n × Fin T => ((kt.2.castSucc, kt.1) : Fin (T + 1) × n)) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 (Fin.castSucc_injective _ h.1)
  exact hind.precomp hinj

lemma isStdGaussianMatrix_G1 {g : Fin (T + 1) × n → Ω → ℝ} (hg : IsStdGaussianIID μ g) :
    IsStdGaussianMatrix μ (G1 g) := by
  obtain ⟨hm, hind, hdist⟩ := hg
  refine ⟨fun kt => hm _, ?_, fun kt => hdist _⟩
  have hinj : Function.Injective (fun kt : n × Fin T => ((kt.2.succ, kt.1) : Fin (T + 1) × n)) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 (Fin.succ_injective _ h.1)
  exact hind.precomp hinj

/-! ## Proposition 6 -/

/-- `ν_δ = σ_vκ_δ/√T = (σ_v/√T)(√n + √(m+ns) + √(2 ln(2(s+1)/δ)))` (proof of Proposition 6). -/
def nuDelta (n m s : Type*) [Fintype n] [Fintype m] [Fintype s] (σ δ : ℝ) (T : ℕ) : ℝ :=
  σ / √(T : ℝ) * (√(Fintype.card n : ℝ) + √(Fintype.card (m ⊕ s × n) : ℝ) +
    √(2 * Real.log (2 * (Fintype.card s + 1) / δ)))

lemma nuDelta_nonneg {σ δ : ℝ} (hσ : 0 ≤ σ) : 0 ≤ nuDelta n m s σ δ T := by
  unfold nuDelta
  positivity

/-- `κ_δ = √n + √(m+ns) + √(2 ln(2(s+1)/δ))`, Proposition 6. -/
def kappaDelta (n m s : Type*) [Fintype n] [Fintype m] [Fintype s] (δ : ℝ) : ℝ :=
  √(Fintype.card n : ℝ) + √(Fintype.card (m ⊕ s × n) : ℝ) +
    √(2 * Real.log (2 * (Fintype.card s + 1) / δ))

/-- The number of columns of `Φ_p`: `|m ⊕ s × n| = m + ns`. -/
lemma card_sum_prod :
    Fintype.card (m ⊕ s × n) = Fintype.card m + Fintype.card n * Fintype.card s := by
  rw [Fintype.card_sum, Fintype.card_prod, Nat.mul_comm]

/-- `ν_δ = σ_vκ_δ/√T`. -/
lemma nuDelta_eq (σ δ : ℝ) (T : ℕ) :
    nuDelta n m s σ δ T = σ / √(T : ℝ) * kappaDelta n m s δ := rfl

/-- `γ_δ = (σ_v²/T)κ_δ²(α̂p̄ + 1)²`, eq. (43). -/
def gammaDelta (n m s : Type*) [Fintype n] [Fintype m] [Fintype s] (σ δ : ℝ) (T : ℕ)
    (αhat pbar : ℝ) : ℝ :=
  σ ^ 2 / (T : ℝ) * kappaDelta n m s δ ^ 2 * (αhat * pbar + 1) ^ 2

/-- `γ_δ = ν_δ²(α̂p̄ + 1)²`. -/
lemma gammaDelta_eq (σ δ : ℝ) (T : ℕ) (αhat pbar : ℝ) :
    gammaDelta n m s σ δ T αhat pbar = nuDelta n m s σ δ T ^ 2 * (αhat * pbar + 1) ^ 2 := by
  rw [gammaDelta, nuDelta_eq, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg T)]

/-- The dataset `D₀` with the noise of the first experiment replaced by `v`. -/
def Signals.withNoise (D₀ : Signals n m s) (v : ℕ → n → ℝ) : Signals n m s := { D₀ with v := v }

/-- The bound on `‖W̃‖₂` in the proof of **Proposition 6** (Appendix B). Conditionally on the input,
initial state, scheduling signal and instruments (`D₀`), with the noise `v = σ_v g` of the first
experiment Gaussian (Assumption 1.IV) and the Gaussian-matrix bound assumed, the event
`‖W̃‖₂ ≤ ν_δ(‖𝐀_o‖₂p̄ + 1) = (σ_v/√T)κ_δ(‖𝐀_o‖₂p̄ + 1)` fails with probability at most `δ`. -/
theorem proposition6_norm (μ : Measure Ω) (D₀ : Signals n m s) (v : Ω → ℕ → n → ℝ) (hT : 0 < T)
    {Ao : s → Matrix n n ℝ} {σ δ : ℝ} {ι : Type*} {vert : ι → s → ℝ} {pb : s → ℝ}
    (hpb : ∀ j i, |vert j i| ≤ pb i) (hp : ∀ t : Fin T, D₀.p t ∈ Pset vert)
    {S : Matrix (m ⊕ s × n) (m ⊕ s × n) ℝ} (hS : S.PosDef) (hSS : S * S = D₀.Riv T)
    (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (g : Fin (T + 1) × n → Ω → ℝ) (hg : ∀ ω (κ : Fin (T + 1) × n), v ω κ.1 κ.2 = σ * g κ ω)
    (hgauss : IsStdGaussianIID μ g)
    (hvers : ∀ G : Ω → Matrix n (Fin T) ℝ, IsStdGaussianMatrix μ G → GaussMatrixBound μ G) :
    μ {ω | ¬ ‖(D₀.withNoise (v ω)).Wiv T Ao * S⁻¹‖ ≤
      nuDelta n m s σ δ T * (‖stack Ao‖ * vnorm pb + 1)} ≤ ENNReal.ofReal δ := by
  set Ψ := D₀.Psi T S with hΨdef
  have hΨ : Ψᵀ * Ψ = 1 := Psi_orthonormal hS hSS
  have hΨn : ‖Ψ‖ ≤ 1 := norm_le_one_of_isometry hΨ
  -- the threshold `t` and `c = √n + √(m+ns) + t`
  set N : ℝ := Fintype.card s + 1 with hN
  have hN1 : 1 ≤ N := by
    have := Nat.cast_nonneg (α := ℝ) (Fintype.card s)
    linarith
  have hlog : 0 ≤ Real.log (2 * N / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  set t := √(2 * Real.log (2 * N / δ)) with htdef
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = 2 * Real.log (2 * N / δ) := Real.sq_sqrt (by positivity)
  set c := √(Fintype.card n : ℝ) + √(Fintype.card (m ⊕ s × n) : ℝ) + t with hcdef
  have hc0 : 0 ≤ c := by positivity
  -- `Di i = Δᵢ = diag(pⁱ₀, …, pⁱ_{T-1})` and `‖ΔᵢΨ‖₂ ≤ p̄ᵢ`
  have hpb0 : ∀ i, 0 ≤ pb i := fun i => (abs_nonneg _).trans (abs_le_of_mem_Pset hpb (hp ⟨0, hT⟩) i)
  set Di : s → Matrix (Fin T) (Fin T) ℝ := fun i => diagonal fun t : Fin T => D₀.p t i with hDidef
  have hDi : ∀ i, ‖Di i * Ψ‖ ≤ pb i := fun i =>
    calc ‖Di i * Ψ‖ ≤ ‖Di i‖ * ‖Ψ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ pb i * 1 := mul_le_mul (norm_diagonal_le _ (hpb0 i) fun t => abs_le_of_mem_Pset hpb (hp t) i)
          hΨn (norm_nonneg _) (hpb0 i)
      _ = pb i := mul_one _
  -- the `s + 1` events, each of probability at most `2exp(-t²/2)`
  have hG0 := hvers _ (isStdGaussianMatrix_G0 hgauss)
  have hG1 := hvers _ (isStdGaussianMatrix_G1 hgauss)
  let E : Option s → Set Ω := fun o => match o with
    | none => {ω | c * 1 < ‖G1 g ω * Ψ‖}
    | some i => {ω | c * pb i < ‖G0 g ω * (Di i * Ψ)‖}
  have hE : ∀ o, μ (E o) ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / 2)) := by
    rintro (_ | i)
    · exact gauss_mul_le hG1 Ψ hΨn ht0
    · exact gauss_mul_le hG0 _ (hDi i) ht0
  -- on the complement of the events, the bound on `‖W̃‖₂` of Appendix B holds
  have hsub : {ω | ¬ ‖(D₀.withNoise (v ω)).Wiv T Ao * S⁻¹‖ ≤
      nuDelta n m s σ δ T * (‖stack Ao‖ * vnorm pb + 1)} ⊆ ⋃ o, E o := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    have h1 : ‖G1 g ω * Ψ‖ ≤ c := by
      have := hnot none
      simp only [E, Set.mem_ofPred_eq, not_lt, mul_one] at this
      exact this
    have h0 : ∀ i, ‖G0 g ω * (Di i * Ψ)‖ ≤ c * pb i := fun i => by
      have := hnot (some i)
      simp only [E, Set.mem_ofPred_eq, not_lt] at this
      exact this
    apply hω
    set D := D₀.withNoise (v ω) with hDdef
    -- `V₀ = σ_vG₀`, `V₁ = σ_vG₁`
    have hV0 : D.V0 T = σ • G0 g ω := by
      ext k t
      have := hg ω (t.castSucc, k)
      simp only [Fin.val_castSucc] at this
      simp [hDdef, Signals.V0, Signals.withNoise, dmat, G0, this]
    have hV1 : D.V1 T = σ • G1 g ω := by
      ext k t
      have := hg ω (t.succ, k)
      simp only [Fin.val_succ] at this
      simp [hDdef, Signals.V1, Signals.withNoise, dmat, shift, G1, this]
    have hPsi : D.Psi T S = Ψ := rfl
    -- the block rows of `V₀(p)Ψ`
    have hblk : ∀ i, ‖blockRow (D.V0p T * Ψ) i‖ ≤ σ * c * pb i := fun i => by
      rw [blockRow_V0p_mul, hV0, Matrix.smul_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
      have hpi : (fun t : Fin T => D.p t i) = fun t : Fin T => D₀.p t i := rfl
      rw [hpi, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h0 i) hσ.le
    have hV0p : ‖D.V0p T * Ψ‖ ≤ σ * c * vnorm pb := by
      refine (norm_le_blockRows _).trans ?_
      rw [show σ * c * vnorm pb = √((σ * c) ^ 2 * ∑ i, pb i ^ 2) by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hσ.le hc0), vnorm,
          EuclideanSpace.norm_eq]
        simp only [Real.norm_eq_abs, sq_abs]]
      refine Real.sqrt_le_sqrt ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hblk i) 2 |>.trans_eq (by ring)
    have hV1Ψ : ‖D.V1 T * Ψ‖ ≤ σ * c := by
      rw [hV1, Matrix.smul_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
      exact mul_le_mul_of_nonneg_left h1 hσ.le
    have hW0 : ‖D.W0 T Ao * Ψ‖ ≤ σ * c * (‖stack Ao‖ * vnorm pb + 1) :=
      calc ‖D.W0 T Ao * Ψ‖ = ‖stack Ao * (D.V0p T * Ψ) - D.V1 T * Ψ‖ := by
            rw [Signals.W0, Matrix.sub_mul, Matrix.mul_assoc]
        _ ≤ ‖stack Ao * (D.V0p T * Ψ)‖ + ‖D.V1 T * Ψ‖ := norm_sub_le _ _
        _ ≤ ‖stack Ao‖ * ‖D.V0p T * Ψ‖ + ‖D.V1 T * Ψ‖ := by
            gcongr
            exact Matrix.l2_opNorm_mul _ _
        _ ≤ ‖stack Ao‖ * (σ * c * vnorm pb) + σ * c := by gcongr
        _ = σ * c * (‖stack Ao‖ * vnorm pb + 1) := by ring
    rw [whitened_eq, hPsi, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr
      (Real.sqrt_nonneg _))]
    calc (√(T : ℝ))⁻¹ * ‖D.W0 T Ao * Ψ‖ ≤ (√(T : ℝ))⁻¹ * (σ * c * (‖stack Ao‖ * vnorm pb + 1)) :=
          mul_le_mul_of_nonneg_left hW0 (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = nuDelta n m s σ δ T * (‖stack Ao‖ * vnorm pb + 1) := by
          rw [nuDelta, ← hN, ← htdef, ← hcdef]
          ring
  -- the union bound
  calc μ {ω | ¬ ‖(D₀.withNoise (v ω)).Wiv T Ao * S⁻¹‖ ≤
        nuDelta n m s σ δ T * (‖stack Ao‖ * vnorm pb + 1)}
      ≤ μ (⋃ o, E o) := measure_mono hsub
    _ ≤ ∑ o, μ (E o) := measure_iUnion_fintype_le μ E
    _ ≤ ∑ _o : Option s, ENNReal.ofReal (2 * Real.exp (-t ^ 2 / 2)) :=
        Finset.sum_le_sum fun o _ => hE o
    _ = ENNReal.ofReal δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        rw [ht2, show -(2 * Real.log (2 * N / δ)) / 2 = -Real.log (2 * N / δ) by ring,
          Real.exp_neg, Real.exp_log (by positivity)]
        push_cast
        rw [← hN]
        field_simp

/-- **Proposition 6**: conditionally on the input, initial state, scheduling signal and instruments
(`D₀`), under Assumption 1.IV (`v = σ_v g`, `g` i.i.d. standard Gaussian), with `Φⁱᵛ_p` of full row
rank (`S ≻ 0`, `S S = R`) and `δ ∈ (0,1)`, Assumption 4 holds with `γ = γ_δ` of (43), for any
`α̂ ≥ ‖𝐀_o‖₂`, with probability at least `1 - δ`. -/
theorem proposition6 (μ : Measure Ω) (D₀ : Signals n m s) (v : Ω → ℕ → n → ℝ) (hT : 0 < T)
    {Ao : s → Matrix n n ℝ} {αhat σ δ : ℝ} (hα : ‖stack Ao‖ ≤ αhat) {ι : Type*}
    {vert : ι → s → ℝ} {pb : s → ℝ}
    (hpb : ∀ j i, |vert j i| ≤ pb i) (hp : ∀ t : Fin T, D₀.p t ∈ Pset vert)
    {S : Matrix (m ⊕ s × n) (m ⊕ s × n) ℝ} (hS : S.PosDef) (hSS : S * S = D₀.Riv T)
    (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (g : Fin (T + 1) × n → Ω → ℝ) (hg : ∀ ω (κ : Fin (T + 1) × n), v ω κ.1 κ.2 = σ * g κ ω)
    (hgauss : IsStdGaussianIID μ g)
    (hvers : ∀ G : Ω → Matrix n (Fin T) ℝ, IsStdGaussianMatrix μ G → GaussMatrixBound μ G) :
    μ {ω | ¬ (((D₀.withNoise (v ω)).Wiv T Ao * S⁻¹) * ((D₀.withNoise (v ω)).Wiv T Ao * S⁻¹)ᵀ ≤
      gammaDelta n m s σ δ T αhat (vnorm pb) • (1 : Matrix n n ℝ))} ≤
      ENNReal.ofReal δ := by
  refine le_trans (measure_mono ?_)
    (proposition6_norm (Ao := Ao) μ D₀ v hT hpb hp hS hSS hσ hδ0 hδ1 g hg hgauss hvers)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  intro hW
  apply hω
  have hν := nuDelta_nonneg (n := n) (m := m) (s := s) (δ := δ) (T := T) hσ.le
  have h1 : ‖(D₀.withNoise (v ω)).Wiv T Ao * S⁻¹‖ ≤ nuDelta n m s σ δ T * (αhat * vnorm pb + 1) :=
    hW.trans (mul_le_mul_of_nonneg_left
      (by linarith [mul_le_mul_of_nonneg_right hα (vnorm_nonneg pb)]) hν)
  rw [gammaDelta_eq, ← mul_pow]
  exact mul_transpose_le_of_norm_le h1

end

end LPVMRC
