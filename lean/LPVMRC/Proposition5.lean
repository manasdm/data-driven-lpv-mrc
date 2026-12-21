import LPVMRC.Proposition2

/-!
# Proposition 5 — LMI condition for closed-loop stability: certificate and synthesis

Paper, Section 5 (eqs. (39)–(41)) and Section 5.1. Let `𝐏 ≻ 0`, `X̄ⁱᵛ₀𝐐_x = 𝐏` and
`𝐊_x = Ūⁱᵛ₀𝐐_x𝐏⁻¹`. By (38), the true closed-loop matrix is `(X̄ⁱᵛ₁ + W̄ⁱᵛ₀)𝐐_x𝐏⁻¹`, and, by
Proposition 2, `𝐊_x` is stabilizing if, for all `p⁺ ∈ ℙ`,

  `𝐏 - [F_{p⁺}(X̄ⁱᵛ₁𝐐_x + W̄ⁱᵛ₀𝐐_x)]𝐏⁻¹[⋆]ᵀ ≻ 0`.                                         (39)

The noise enters only through `W̄ⁱᵛ₀𝐐_x = W̃(S𝐐_x)`, eq. (40), with `S = R^{1/2}` and the whitened
noise-induced term `W̃ = W̄ⁱᵛ₀S⁻¹` (`closedLoop_whitened`), so that (39) reads

  `𝐏 - [F_{p⁺}(X̄ⁱᵛ₁𝐐_x + W̃S𝐐_x)]𝐏⁻¹[⋆]ᵀ ≻ 0`.                                          (41)

**Proposition 5.** Let `W̃W̃ᵀ ⪯ γIₙ` (Assumption 4), and let `𝐏 ≻ 0`, `𝐐_x` with `X̄ⁱᵛ₀𝐐_x = 𝐏`.
If there is `τ > 0` with `Λ(𝗉ʲ) ≻ 0` for all vertices `𝗉ʲ`, where

  `Λ(p) = [𝐏 - τγ ppᵀ⊗Iₙ, (p⊗Iₙ)X̄ⁱᵛ₁𝐐_x, 0; ⋆, 𝐏, 𝐐_xᵀS; ⋆, ⋆, τI_{m+ns}]`,                (42)

then (41) holds for all `p⁺ ∈ ℙ` (`proposition5_lyap41`; equivalently (39), `proposition5_lyap39`)
and `𝐊_x = Ūⁱᵛ₀𝐐_x𝐏⁻¹` is stabilizing (`proposition5`).

The proof follows the paper's proof, organized in four steps:
* Step 1 (Schur complement): (41) is equivalent to the block inequality
  `[𝐏, F_{p⁺}(X̄ⁱᵛ₁ + W̃S)𝐐_x; ⋆, 𝐏] ≻ 0` (Schur complement with respect to the (2,2) block,
  `posDef_fromBlocks₂₂_iff`; in the dual form (25), `lyap25_iff_lyapBlock`), which reads
  `L₀ + EW̃D + (EW̃D)ᵀ ≻ 0`, `L₀ = [𝐏, F_{p⁺}X̄ⁱᵛ₁𝐐_x; ⋆, 𝐏]`, `E = [F_{p⁺}; 0]`, `D = [0  S𝐐_x]`
  (`lyap_whitened`);
* Step 2 (Young's inequality, with Assumption 4): `EW̃D + (EW̃D)ᵀ ⪰ -τγEEᵀ - τ⁻¹DᵀD` (written as the
  positive semidefiniteness of a sum of a block-diagonal matrix and `τ⁻¹YYᵀ`), with
  `EEᵀ = blkdiag(F_pF_pᵀ, 0)`;
* Step 3 (Schur complement with respect to `τI`): `Λ(p⁺) ≻ 0` gives the inequality of Step 1.
  Steps 2 and 3 are `robust_of_LMIcore`; here `F_pF_pᵀ = ppᵀ ⊗ Iₙ` (`Fp_mul_transpose_eq`);
* Step 4 (convexity): `p ↦ F_pF_pᵀ` is matrix-convex (`Fp_mul_transpose_convex`: for `a + b = 1`,
  `aF_pF_pᵀ + bF_qF_qᵀ - F_{ap+bq}F_{ap+bq}ᵀ = ab(F_p - F_q)(F_p - F_q)ᵀ ⪰ 0`), so `Λ(p)` is concave
  in `p` (`LMIcore_concave`) and the vertex conditions imply `Λ(p⁺) ≻ 0` on `ℙ`
  (`posDef_on_convexHull_of_concave`);
* conclusion: the block inequality holds on `ℙ` for the true noise term (`proposition5_block`),
  hence (39) and (41), and stability follows from (38) and Proposition 2 (`proposition5`).

The core step is stated for arbitrary `X, W, 𝐐`; the paper's (42) is its instance with
`X = X̄ⁱᵛ₁S⁻¹`, `W = W̃` and `𝐐 = S𝐐_x` (`LMI42_eq`), since `(X̄ⁱᵛ₁ + W̄ⁱᵛ₀)𝐐_x = (X + W̃)S𝐐_x`.
`R^{1/2}` is represented by any `S ≻ 0` (only symmetry and invertibility of `S` are used).

The two uses of Proposition 5 in the paper: (i) the a-posteriori certificate of the gain
`𝐊_x = Ūⁱᵛ₀𝐆_x`, `𝐆_x = 𝐐_x𝐏⁻¹`, from (37), with `(𝐏, 𝐐_x)` replaced by `(𝐏̃, 𝐆_x𝐏̃)`
(`proposition5_certificate`), and (ii) the robust synthesis, with the LMI constraint of (37) replaced
by `Λ(𝗉ʲ) ≻ 0` (`SDP42Feasible`, `proposition5_synthesis`). The 3×3 block matrix (42) is
represented with the block structure `((1, 2), 3)`. Hypotheses as in the paper; `γ ≥ 0`, `0 ∉ ℙ`
(standing assumption of Section 4.2) and a nonempty vertex set.
-/

open Matrix
open scoped MatrixOrder Kronecker

set_option linter.unusedSectionVars false

namespace LPVMRC

noncomputable section

variable {n m s : Type*} [Fintype n] [Fintype m] [Fintype s]
  [DecidableEq n] [DecidableEq m] [DecidableEq s]

/-- `F_pF_pᵀ = ppᵀ ⊗ Iₙ`. -/
lemma Fp_mul_transpose_eq (p : s → ℝ) :
    (Fp (n := n) p) * (Fp (n := n) p)ᵀ = (vecMulVec p p) ⊗ₖ (1 : Matrix n n ℝ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [mul_apply, transpose_apply, Fp_apply, kroneckerMap_apply, vecMulVec_apply, one_apply]
  by_cases h : k = l
  · subst h
    simp [ite_mul, mul_ite]
  · simp [ite_mul, mul_ite, h]

/-- Matrix convexity of `p ↦ F_pF_pᵀ` (two-point form), used in Step 4. -/
lemma Fp_mul_transpose_convex (p q : s → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    (Fp (n := n) (a • p + b • q)) * (Fp (n := n) (a • p + b • q))ᵀ ≤
      a • ((Fp (n := n) p) * (Fp (n := n) p)ᵀ) + b • ((Fp (n := n) q) * (Fp (n := n) q)ᵀ) := by
  rw [Matrix.le_iff, Fp_affine]
  have key : a • ((Fp (n := n) p) * (Fp (n := n) p)ᵀ) + b • ((Fp (n := n) q) * (Fp (n := n) q)ᵀ) -
      (a • Fp (n := n) p + b • Fp (n := n) q) * (a • Fp (n := n) p + b • Fp (n := n) q)ᵀ =
      (a * b) • ((Fp (n := n) p - Fp (n := n) q) * (Fp (n := n) p - Fp (n := n) q)ᵀ) := by
    obtain rfl : b = 1 - a := by linarith
    simp only [transpose_add, transpose_smul, transpose_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
    module
  rw [key]
  exact (posSemidef_mul_transpose_self _).smul (mul_nonneg ha hb)

/-- A positive semidefinite matrix in the `(1,1)` block of a nested block matrix. -/
lemma posSemidef_blk11 {a b c : Type*} [Fintype a] [Fintype b] [Fintype c] [DecidableEq a]
    [DecidableEq b] [DecidableEq c] {M : Matrix a a ℝ} (hM : M.PosSemidef) :
    (fromBlocks (fromBlocks M (0 : Matrix a b ℝ) 0 (0 : Matrix b b ℝ)) (0 : Matrix (a ⊕ b) c ℝ) 0
      (0 : Matrix c c ℝ)).PosSemidef := by
  have h1 : (fromBlocks M (0 : Matrix a b ℝ) 0 (0 : Matrix b b ℝ)).PosSemidef := by
    have := hM.mul_mul_transpose (fromRows (1 : Matrix a a ℝ) (0 : Matrix b a ℝ))
    rw [fromRows_mul, transpose_fromRows, fromRows_mul_fromCols] at this
    simpa using this
  have := h1.mul_mul_transpose (fromRows (1 : Matrix (a ⊕ b) (a ⊕ b) ℝ) (0 : Matrix c (a ⊕ b) ℝ))
  rw [fromRows_mul, transpose_fromRows, fromRows_mul_fromCols] at this
  simpa using this

/-! ## The Lyapunov inequality (39), its whitened form (41), and Step 1 -/

/-- The matrix of the Lyapunov LMI at the scheduling point `p` (generic data `X`, `𝐐`):
`[𝐏, F_pX𝐐; ⋆, 𝐏]`. With `X = X̄ⁱᵛ₁ + W̄ⁱᵛ₀`, `𝐐 = 𝐐_x` it is the block form of (39) (Step 1); with
`X = X̄ⁱᵛ₁`, `𝐐 = 𝐐_x` it is the matrix `L₀` of Step 1, i.e., the matrix of the LMI in (37). -/
def lyapBlock {r : Type*} [Fintype r] (P : Matrix (s × n) (s × n) ℝ) (p : s → ℝ)
    (X : Matrix n r ℝ) (Q : Matrix r (s × n) ℝ) :
    Matrix ((s × n) ⊕ (s × n)) ((s × n) ⊕ (s × n)) ℝ :=
  fromBlocks P (Fp (n := n) p * X * Q) (Fp (n := n) p * X * Q)ᵀ P

/-- **Step 1** (Schur complement): the Lyapunov inequality in the dual form (25),
`𝐏⁻¹ - [*]ᵀ𝐏⁻¹F_pX𝐆 ≻ 0` with `𝐆 = 𝐐𝐏⁻¹`, is equivalent to the block inequality
`[𝐏, F_pX𝐐; ⋆, 𝐏] ≻ 0` (as in the proof of Proposition 2 and in the derivation of (28)). The Schur
complement with respect to the (2,2) block gives the form (39)/(41), `𝐏 - F_pX𝐐𝐏⁻¹(F_pX𝐐)ᵀ ≻ 0`
(`posDef_fromBlocks₂₂_iff`). -/
lemma lyap25_iff_lyapBlock {r : Type*} [Fintype r] {P : Matrix (s × n) (s × n) ℝ}
    (hP : P.PosDef) (p : s → ℝ) (X : Matrix n r ℝ) (Q : Matrix r (s × n) ℝ) :
    (P⁻¹ - (Fp (n := n) p * X * (Q * P⁻¹))ᵀ * P⁻¹ * (Fp (n := n) p * X * (Q * P⁻¹))).PosDef ↔
      (lyapBlock P p X Q).PosDef := by
  have h : Fp (n := n) p * X * (Q * P⁻¹) * P * (Fp (n := n) p * X * (Q * P⁻¹))ᵀ =
      Fp (n := n) p * X * Q * P⁻¹ * (Fp (n := n) p * X * Q)ᵀ := by
    simp only [transpose_mul, hP.inv_transpose, Matrix.mul_assoc, hP.inv_mul_cancel_left]
  rw [← lyap_dual_iff hP, h]
  unfold lyapBlock
  exact (posDef_fromBlocks₂₂_iff _ _ hP).symm

/-- `E = [F_p; 0]` in Step 1. -/
def Emat (p : s → ℝ) : Matrix ((s × n) ⊕ (s × n)) n ℝ :=
  fromRows (Fp (n := n) p) (0 : Matrix (s × n) n ℝ)

/-- `D = [0  𝐐]` in Step 1 (with `𝐐 = S𝐐_x`). -/
def Dmat {r : Type*} (Q : Matrix r (s × n) ℝ) : Matrix r ((s × n) ⊕ (s × n)) ℝ :=
  fromCols (0 : Matrix r (s × n) ℝ) Q

/-- `EWD = [0, F_pW𝐐; 0, 0]`, `E = [F_p; 0]`, `D = [0 𝐐]`. -/
lemma Emat_mul_Dmat {r : Type*} [Fintype r] (p : s → ℝ) (W : Matrix n r ℝ)
    (Q : Matrix r (s × n) ℝ) :
    Emat p * W * Dmat Q = fromBlocks 0 (Fp (n := n) p * W * Q) 0 0 := by
  rw [Emat, Dmat, fromRows_mul, fromRows_mul_fromCols]
  simp

/-- `[𝐏, F_p(X + W)𝐐; ⋆, 𝐏] = [𝐏, F_pX𝐐; ⋆, 𝐏] + EWD + (EWD)ᵀ`, `E = [F_p; 0]`, `D = [0 𝐐]`. -/
lemma lyapBlock_add {r : Type*} [Fintype r] (P : Matrix (s × n) (s × n) ℝ) (p : s → ℝ)
    (X W : Matrix n r ℝ) (Q : Matrix r (s × n) ℝ) :
    lyapBlock P p (X + W) Q =
      lyapBlock P p X Q + Emat p * W * Dmat Q + (Emat p * W * Dmat Q)ᵀ := by
  rw [Emat_mul_Dmat, fromBlocks_transpose]
  simp only [lyapBlock, fromBlocks_add, transpose_zero, Matrix.mul_add, Matrix.add_mul,
    transpose_add, add_zero]

/-- **Eq. (40)** in the true closed-loop matrix: inserting `S⁻¹S = I`,
`(X̄ⁱᵛ₁ + W̄ⁱᵛ₀)𝐆 = X̄ⁱᵛ₁𝐆 + W̃(S𝐆)`, with the whitened noise term `W̃ = W̄ⁱᵛ₀S⁻¹`. With this identity
(`𝐆 = 𝐐_x`), (39) is (41). -/
lemma closedLoop_whitened (D : Signals n m s) (T : ℕ) (Ao : s → Matrix n n ℝ)
    {S : Matrix (m ⊕ s × n) (m ⊕ s × n) ℝ} (hS : S.PosDef) {k : Type*} [Fintype k]
    [DecidableEq k] (G : Matrix (m ⊕ s × n) k ℝ) :
    (D.Xiv1 T + D.Wiv T Ao) * G = D.Xiv1 T * G + (D.Wiv T Ao * S⁻¹) * (S * G) := by
  rw [Matrix.add_mul, Matrix.mul_assoc (D.Wiv T Ao), hS.inv_mul_cancel_left]

/-- **Step 1**, the splitting of the block inequality: the block form of the Lyapunov inequality
(39) of the true closed loop, written in terms of the whitened noise term `W̃ = W̄ⁱᵛ₀S⁻¹`:
`[𝐏, F_p(X̄ⁱᵛ₁ + W̄ⁱᵛ₀)𝐐_x; ⋆, 𝐏] = L₀ + EW̃D + (EW̃D)ᵀ`, with `L₀ = [𝐏, F_pX̄ⁱᵛ₁𝐐_x; ⋆, 𝐏]` and
`D = [0  S𝐐_x]`. -/
theorem lyap_whitened (D : Signals n m s) (T : ℕ) (Ao : s → Matrix n n ℝ)
    {S : Matrix (m ⊕ s × n) (m ⊕ s × n) ℝ} (hS : S.PosDef) (P : Matrix (s × n) (s × n) ℝ)
    (p : s → ℝ) (Qx : Matrix (m ⊕ s × n) (s × n) ℝ) :
    lyapBlock P p (D.Xiv1 T + D.Wiv T Ao) Qx =
      lyapBlock P p (D.Xiv1 T) Qx + Emat p * (D.Wiv T Ao * S⁻¹) * Dmat (S * Qx) +
        (Emat p * (D.Wiv T Ao * S⁻¹) * Dmat (S * Qx))ᵀ := by
  have h1 : ∀ X : Matrix n (m ⊕ s × n) ℝ, lyapBlock P p (X * S⁻¹) (S * Qx) = lyapBlock P p X Qx := by
    intro X
    simp only [lyapBlock, Matrix.mul_assoc, hS.inv_mul_cancel_left]
  rw [← h1 (D.Xiv1 T + D.Wiv T Ao), Matrix.add_mul, lyapBlock_add, h1]

/-! ## Steps 2, 3 and 4 -/

/-- The matrix of the robust LMI at the scheduling point `p` (generic data `X`, `𝐐`):
`[𝐏 - τγF_pF_pᵀ, F_pX𝐐; ⋆, 𝐏, 𝐐ᵀ; ⋆, ⋆, τI]`. -/
def LMIcore {r : Type*} [Fintype r] [DecidableEq r] (P : Matrix (s × n) (s × n) ℝ) (p : s → ℝ)
    (X : Matrix n r ℝ) (Q : Matrix r (s × n) ℝ) (τ γ : ℝ) :
    Matrix (((s × n) ⊕ (s × n)) ⊕ r) (((s × n) ⊕ (s × n)) ⊕ r) ℝ :=
  fromBlocks
    (fromBlocks (P - (τ * γ) • ((Fp (n := n) p) * (Fp (n := n) p)ᵀ))
      (Fp (n := n) p * X * Q) (Fp (n := n) p * X * Q)ᵀ P)
    (fromRows (0 : Matrix (s × n) r ℝ) Qᵀ) (fromRows (0 : Matrix (s × n) r ℝ) Qᵀ)ᵀ
    (τ • (1 : Matrix r r ℝ))

/-- **Step 4**: the matrix of the robust LMI is concave in `p` (Loewner order). -/
lemma LMIcore_concave {r : Type*} [Fintype r] [DecidableEq r] (P : Matrix (s × n) (s × n) ℝ)
    (X : Matrix n r ℝ) (Q : Matrix r (s × n) ℝ) {τ γ : ℝ} (hτγ : 0 ≤ τ * γ) (p q : s → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • LMIcore P p X Q τ γ + b • LMIcore P q X Q τ γ ≤ LMIcore P (a • p + b • q) X Q τ γ := by
  rw [Matrix.le_iff]
  have hΔ := (Matrix.le_iff.mp (Fp_mul_transpose_convex (n := n) p q ha hb hab)).smul hτγ
  convert posSemidef_blk11 (b := s × n) (c := r) hΔ using 1
  obtain rfl : b = 1 - a := by linarith
  simp only [LMIcore, fromBlocks_smul, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg]
  congr 1
  · congr 1
    · simp only [smul_add, smul_neg, smul_smul]
      module
    · rw [Fp_affine]
      simp only [Matrix.add_mul, Matrix.smul_mul]
      module
    · rw [Fp_affine]
      simp only [Matrix.add_mul, Matrix.smul_mul, transpose_add, transpose_smul]
      module
    · module
  · module
  · module
  · module

/-- **Steps 2 and 3** at one scheduling point (Young's inequality with Assumption 4, and the Schur
complement with respect to `τI`): the robust LMI implies the inequality of Step 1 (generic data),
i.e. `[𝐏, F_p(X + W)𝐐; ⋆, 𝐏] ≻ 0`, for every `W` with `WWᵀ ⪯ γI`. -/
theorem robust_of_LMIcore {r : Type*} [Fintype r] [DecidableEq r] {P : Matrix (s × n) (s × n) ℝ}
    {p : s → ℝ} {X W : Matrix n r ℝ} {Q : Matrix r (s × n) ℝ} {τ γ : ℝ} (hτ : 0 < τ)
    (_hγ : 0 ≤ γ) (hW : W * Wᵀ ≤ γ • (1 : Matrix n n ℝ))
    (hL : (LMIcore P p X Q τ γ).PosDef) :
    (lyapBlock P p X Q + Emat p * W * Dmat Q + (Emat p * W * Dmat Q)ᵀ).PosDef := by
  set F : Matrix (s × n) n ℝ := Fp p with hF
  have hτI : (τ • (1 : Matrix r r ℝ)).PosDef := PosDef.one.smul hτ
  have hinv : (τ • (1 : Matrix r r ℝ))⁻¹ = τ⁻¹ • 1 := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hτ.ne',
      one_smul]
  -- Step 3: Schur complement with respect to `τI`
  have h1 := (posDef_fromBlocks₂₂_iff _ _ hτI).mp hL
  have e1 : fromRows (0 : Matrix (s × n) r ℝ) Qᵀ * (τ • (1 : Matrix r r ℝ))⁻¹ *
      (fromRows (0 : Matrix (s × n) r ℝ) Qᵀ)ᵀ = fromBlocks 0 0 0 (τ⁻¹ • (Qᵀ * Q)) := by
    rw [hinv, fromRows_mul, transpose_fromRows, fromRows_mul_fromCols]
    simp [Matrix.mul_smul, Matrix.smul_mul]
  rw [e1, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add] at h1
  simp only [neg_zero, add_zero, ← sub_eq_add_neg] at h1
  -- Step 2 (Young's inequality and `WWᵀ ⪯ γI`):
  -- `[τγFFᵀ, FW𝐐; ⋆, τ⁻¹𝐐ᵀ𝐐] = blkdiag(τ(γFFᵀ - FWWᵀFᵀ), 0) + τ⁻¹YYᵀ ⪰ 0`, `Y = [τFW; 𝐐ᵀ]`
  have hFW : F * W * (F * W)ᵀ ≤ γ • (F * Fᵀ) := by
    calc F * W * (F * W)ᵀ = F * (W * Wᵀ) * Fᵀ := by simp [transpose_mul, Matrix.mul_assoc]
      _ ≤ F * (γ • (1 : Matrix n n ℝ)) * Fᵀ := loewner_congr hW F
      _ = γ • (F * Fᵀ) := by simp [Matrix.mul_smul, Matrix.smul_mul]
  set G : Matrix (s × n) (s × n) ℝ := γ • (F * Fᵀ) - F * W * (F * W)ᵀ with hG
  have hGpsd : (τ • G).PosSemidef := (Matrix.le_iff.mp hFW).smul hτ.le
  have hdiag : (fromBlocks (τ • G) 0 0 (0 : Matrix (s × n) (s × n) ℝ)).PosSemidef := by
    have := hGpsd.mul_mul_transpose
      (fromRows (1 : Matrix (s × n) (s × n) ℝ) (0 : Matrix (s × n) (s × n) ℝ))
    rw [fromRows_mul, transpose_fromRows, fromRows_mul_fromCols] at this
    simpa using this
  set Y : Matrix ((s × n) ⊕ (s × n)) r ℝ := fromRows (τ • (F * W)) Qᵀ with hY
  have hYpsd : (τ⁻¹ • (Y * Yᵀ)).PosSemidef :=
    (posSemidef_mul_transpose_self Y).smul (inv_nonneg.mpr hτ.le)
  have hK : (fromBlocks ((τ * γ) • (F * Fᵀ)) (F * W * Q)
      (F * W * Q)ᵀ (τ⁻¹ • (Qᵀ * Q))).PosSemidef := by
    have hsum := hdiag.add hYpsd
    convert hsum using 1
    have h2 : τ⁻¹ * (τ * τ) = τ := by field_simp
    have h3 : τ⁻¹ * τ = 1 := inv_mul_cancel₀ hτ.ne'
    rw [hY, transpose_fromRows, fromRows_mul_fromCols, fromBlocks_smul, fromBlocks_add]
    simp only [transpose_smul, transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      h2, h3, one_smul, zero_add]
    congr 1
    · rw [hG, smul_sub, smul_smul, sub_add_cancel]
    · simp [transpose_mul, Matrix.mul_assoc]
  have h2 := h1.add_posSemidef hK
  rw [fromBlocks_add] at h2
  have e2 : fromBlocks (P - (τ * γ) • (F * Fᵀ) + (τ * γ) • (F * Fᵀ)) (F * X * Q + F * W * Q)
        ((F * X * Q)ᵀ + (F * W * Q)ᵀ) (P - τ⁻¹ • (Qᵀ * Q) + τ⁻¹ • (Qᵀ * Q)) =
      lyapBlock P p (X + W) Q := by
    simp [lyapBlock, hF, Matrix.mul_add, Matrix.add_mul, transpose_add]
  rw [e2, lyapBlock_add] at h2
  exact h2

/-- The matrix `Λ(p)` of the LMI (42) of the paper at the scheduling point `p`, with the whitening
factor `S = R^{1/2}`: `[𝐏 - τγF_pF_pᵀ, F_pX𝐐; ⋆, 𝐏, 𝐐ᵀS; ⋆, ⋆, τI]`, `F_pF_pᵀ = ppᵀ ⊗ Iₙ`. -/
def LMI42 {r : Type*} [Fintype r] [DecidableEq r] (P : Matrix (s × n) (s × n) ℝ) (p : s → ℝ)
    (X : Matrix n r ℝ) (Q : Matrix r (s × n) ℝ) (S : Matrix r r ℝ) (τ γ : ℝ) :
    Matrix (((s × n) ⊕ (s × n)) ⊕ r) (((s × n) ⊕ (s × n)) ⊕ r) ℝ :=
  fromBlocks
    (fromBlocks (P - (τ * γ) • ((Fp (n := n) p) * (Fp (n := n) p)ᵀ))
      (Fp (n := n) p * X * Q) (Fp (n := n) p * X * Q)ᵀ P)
    (fromRows (0 : Matrix (s × n) r ℝ) (Qᵀ * S)) (fromRows (0 : Matrix (s × n) r ℝ) (Qᵀ * S))ᵀ
    (τ • (1 : Matrix r r ℝ))

/-- The paper's LMI (42) is the generic LMI with `X S⁻¹` and `S𝐐` in place of `X` and `𝐐`. -/
lemma LMI42_eq {r : Type*} [Fintype r] [DecidableEq r] (P : Matrix (s × n) (s × n) ℝ)
    (p : s → ℝ) (X : Matrix n r ℝ) (Q : Matrix r (s × n) ℝ) {S : Matrix r r ℝ} (hS : S.PosDef)
    (τ γ : ℝ) : LMI42 P p X Q S τ γ = LMIcore P p (X * S⁻¹) (S * Q) τ γ := by
  have h1 : Fp (n := n) p * (X * S⁻¹) * (S * Q) = Fp (n := n) p * X * Q := by
    simp only [Matrix.mul_assoc, hS.inv_mul_cancel_left]
  have h2 : (S * Q)ᵀ = Qᵀ * S := by rw [transpose_mul, hS.transpose_eq]
  simp only [LMI42, LMIcore, h1, h2]

/-- A solution of the SDPs (31)/(37) has `𝐏 ≻ 0` (the (1,1) block of the LMI (29)). -/
lemma SDPFeasible.posDef {ι : Type*} [Nonempty ι] {vert : ι → s → ℝ}
    {X1 : Matrix n (m ⊕ s × n) ℝ} {X0 : Matrix (s × n) (m ⊕ s × n) ℝ}
    {Qx Qr : Matrix (m ⊕ s × n) (s × n) ℝ} {P : Matrix (s × n) (s × n) ℝ}
    (h : SDPFeasible vert X1 X0 Qx Qr P) : P.PosDef :=
  (h.2.2 (Classical.arbitrary ι)).fromBlocks_11

variable {Ao : s → Matrix n n ℝ} {Bo : Matrix n m ℝ} {D : Signals n m s}

/-! ## Proposition 5 -/

/-- Steps 1–4 of the proof of Proposition 5: under Assumption 4 and the LMIs (42) at the vertices,
the block form of the Lyapunov inequality of the true closed loop holds on `ℙ`:
`[𝐏, F_p(X̄ⁱᵛ₁ + W̄ⁱᵛ₀)𝐐_x; ⋆, 𝐏] ≻ 0` for all `p ∈ ℙ`. -/
theorem proposition5_block {T : ℕ} {ι : Type*} (vert : ι → s → ℝ)
    {S : Matrix (m ⊕ s × n) (m ⊕ s × n) ℝ} (hS : S.PosDef) {γ : ℝ} (hγ : 0 ≤ γ)
    (hW : (D.Wiv T Ao * S⁻¹) * (D.Wiv T Ao * S⁻¹)ᵀ ≤ γ • (1 : Matrix n n ℝ))
    {P : Matrix (s × n) (s × n) ℝ} {Qx : Matrix (m ⊕ s × n) (s × n) ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hLMI : ∀ j, (LMI42 P (vert j) (D.Xiv1 T) Qx S τ γ).PosDef) :
    ∀ p ∈ Pset vert, (lyapBlock P p (D.Xiv1 T + D.Wiv T Ao) Qx).PosDef := by
  have hc : ∀ j, (LMIcore P (vert j) (D.Xiv1 T * S⁻¹) (S * Qx) τ γ).PosDef := fun j => by
    rw [← LMI42_eq _ _ _ _ hS]
    exact hLMI j
  -- Step 4: from the vertices to `ℙ` (matrix convexity of `p ↦ ppᵀ`)
  have hcP : ∀ p ∈ Pset vert, (LMIcore P p (D.Xiv1 T * S⁻¹) (S * Qx) τ γ).PosDef :=
    posDef_on_convexHull_of_concave (fun p => LMIcore P p (D.Xiv1 T * S⁻¹) (S * Qx) τ γ)
      (fun p q a b ha hb hab =>
        LMIcore_concave P (D.Xiv1 T * S⁻¹) (S * Qx) (mul_nonneg hτ.le hγ) p q ha hb hab)
      (by rintro _ ⟨j, rfl⟩; exact hc j)
  intro p hp
  -- Steps 2 and 3 at `p`, with `W = W̃ = W̄ⁱᵛ₀S⁻¹`, and the splitting of Step 1
  have h41 := robust_of_LMIcore hτ hγ hW (hcP p hp)
  have hL : lyapBlock P p (D.Xiv1 T * S⁻¹) (S * Qx) = lyapBlock P p (D.Xiv1 T) Qx := by
    simp only [lyapBlock, Matrix.mul_assoc, hS.inv_mul_cancel_left]
  rw [hL, ← lyap_whitened D T Ao hS] at h41
  exact h41

/-- **Proposition 5**: the Lyapunov inequality (39) of the true closed loop (38),
`𝐏 - [F_{p⁺}(X̄ⁱᵛ₁𝐐_x + W̄ⁱᵛ₀𝐐_x)]𝐏⁻¹[⋆]ᵀ ≻ 0`, holds for all `p⁺ ∈ ℙ`. -/
theorem proposition5_lyap39 {T : ℕ} {ι : Type*} [Nonempty ι] (vert : ι → s → ℝ)
    {S : Matrix (m ⊕ s × n) (m ⊕ s × n) ℝ} (hS : S.PosDef) {γ : ℝ} (hγ : 0 ≤ γ)
    (hW : (D.Wiv T Ao * S⁻¹) * (D.Wiv T Ao * S⁻¹)ᵀ ≤ γ • (1 : Matrix n n ℝ))
    {P : Matrix (s × n) (s × n) ℝ} {Qx : Matrix (m ⊕ s × n) (s × n) ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hLMI : ∀ j, (LMI42 P (vert j) (D.Xiv1 T) Qx S τ γ).PosDef) :
    ∀ p ∈ Pset vert,
      (P - (Fp (n := n) p * (D.Xiv1 T * Qx + D.Wiv T Ao * Qx)) * P⁻¹ *
        (Fp (n := n) p * (D.Xiv1 T * Qx + D.Wiv T Ao * Qx))ᵀ).PosDef := by
  have hP : P.PosDef := (hLMI (Classical.arbitrary ι)).fromBlocks_11.fromBlocks_22
  intro p hp
  have h39 := proposition5_block vert hS hγ hW hτ hLMI p hp
  unfold lyapBlock at h39
  rw [Matrix.mul_assoc (Fp (n := n) p), Matrix.add_mul] at h39
  -- the Schur complement with respect to the (2,2) block `𝐏`
  exact (posDef_fromBlocks₂₂_iff _ _ hP).mp h39

/-- **Proposition 5**, first conclusion: the whitened Lyapunov inequality (41),
`𝐏 - [F_{p⁺}(X̄ⁱᵛ₁𝐐_x + W̃S𝐐_x)]𝐏⁻¹[⋆]ᵀ ≻ 0` with `W̃ = W̄ⁱᵛ₀S⁻¹`, holds for all `p⁺ ∈ ℙ`. -/
theorem proposition5_lyap41 {T : ℕ} {ι : Type*} [Nonempty ι] (vert : ι → s → ℝ)
    {S : Matrix (m ⊕ s × n) (m ⊕ s × n) ℝ} (hS : S.PosDef) {γ : ℝ} (hγ : 0 ≤ γ)
    (hW : (D.Wiv T Ao * S⁻¹) * (D.Wiv T Ao * S⁻¹)ᵀ ≤ γ • (1 : Matrix n n ℝ))
    {P : Matrix (s × n) (s × n) ℝ} {Qx : Matrix (m ⊕ s × n) (s × n) ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hLMI : ∀ j, (LMI42 P (vert j) (D.Xiv1 T) Qx S τ γ).PosDef) :
    ∀ p ∈ Pset vert,
      (P - (Fp (n := n) p * (D.Xiv1 T * Qx + (D.Wiv T Ao * S⁻¹) * (S * Qx))) * P⁻¹ *
        (Fp (n := n) p * (D.Xiv1 T * Qx + (D.Wiv T Ao * S⁻¹) * (S * Qx)))ᵀ).PosDef := by
  have hP : P.PosDef := (hLMI (Classical.arbitrary ι)).fromBlocks_11.fromBlocks_22
  intro p hp
  have h41 := proposition5_block vert hS hγ hW hτ hLMI p hp
  unfold lyapBlock at h41
  -- eq. (40): `W̄ⁱᵛ₀𝐐_x = W̃(S𝐐_x)`
  rw [Matrix.mul_assoc (Fp (n := n) p), closedLoop_whitened D T Ao hS] at h41
  exact (posDef_fromBlocks₂₂_iff _ _ hP).mp h41

/-- **Proposition 5**, second conclusion: if `X̄ⁱᵛ₀𝐐_x = 𝐏` and `Λ(𝗉ʲ) ≻ 0` for all vertices, the gain
`𝐊_x = Ūⁱᵛ₀𝐐_x𝐏⁻¹` is stabilizing: `𝒱(x,p) = xᵀF_pᵀ𝐏⁻¹F_px` is a Lyapunov function of the true
closed loop `𝐀_o + B_o𝐊_x` (in the sense of Proposition 2). -/
theorem proposition5 (hsys : IsTraj Ao Bo D) {T : ℕ} {ι : Type*} [Nonempty ι]
    (vert : ι → s → ℝ) (h0 : (0 : s → ℝ) ∉ Pset vert)
    {S : Matrix (m ⊕ s × n) (m ⊕ s × n) ℝ} (hS : S.PosDef) {γ : ℝ} (hγ : 0 ≤ γ)
    (hW : (D.Wiv T Ao * S⁻¹) * (D.Wiv T Ao * S⁻¹)ᵀ ≤ γ • (1 : Matrix n n ℝ))
    {P : Matrix (s × n) (s × n) ℝ} {Qx : Matrix (m ⊕ s × n) (s × n) ℝ}
    (hX0 : D.Xiv0 T * Qx = P) {τ : ℝ} (hτ : 0 < τ)
    (hLMI : ∀ j, (LMI42 P (vert j) (D.Xiv1 T) Qx S τ γ).PosDef) :
    IsBiquadLyapunov (Pset vert) P (stack Ao + Bo * (D.Uiv T * Qx * P⁻¹)) := by
  have hP : P.PosDef := (hLMI (Classical.arbitrary ι)).fromBlocks_11.fromBlocks_22
  -- since `X̄ⁱᵛ₀𝐐_x = 𝐏`, the closed loop is (38)
  rw [closedLoop_iv hsys T hP hX0]
  refine proposition2_Q h0 hP _ Qx fun p hp => ?_
  -- Steps 1–4: the block form of (39) on `ℙ`
  have h39 := proposition5_block vert hS hγ hW hτ hLMI p hp
  -- the Schur complement with respect to `𝐏` gives the condition of Proposition 2
  unfold lyapBlock at h39
  have h3 := (posDef_fromBlocks₂₂_iff _ _ hP).mp h39
  convert h3 using 2
  simp only [transpose_mul, Matrix.mul_assoc]

/-- **Use (i) of Proposition 5**, a-posteriori certificate: for a solution of (37), the gain
`𝐊_x = Ūⁱᵛ₀𝐐_x𝐏⁻¹` is stabilizing, with the new Lyapunov matrix `𝐏̃`, if the LMIs (42) hold with
`(𝐏, 𝐐_x)` replaced by `(𝐏̃, 𝐆_x𝐏̃)`, `𝐆_x = 𝐐_x𝐏⁻¹`. -/
theorem proposition5_certificate (hsys : IsTraj Ao Bo D) {T : ℕ} {ι : Type*} [Nonempty ι]
    (vert : ι → s → ℝ) (h0 : (0 : s → ℝ) ∉ Pset vert)
    {S : Matrix (m ⊕ s × n) (m ⊕ s × n) ℝ} (hS : S.PosDef) {γ : ℝ} (hγ : 0 ≤ γ)
    (hW : (D.Wiv T Ao * S⁻¹) * (D.Wiv T Ao * S⁻¹)ᵀ ≤ γ • (1 : Matrix n n ℝ))
    {Qx Qr : Matrix (m ⊕ s × n) (s × n) ℝ} {P : Matrix (s × n) (s × n) ℝ}
    (hsol : SDPFeasible vert (D.Xiv1 T) (D.Xiv0 T) Qx Qr P)
    {Pt : Matrix (s × n) (s × n) ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hLMI : ∀ j, (LMI42 Pt (vert j) (D.Xiv1 T) (Qx * P⁻¹ * Pt) S τ γ).PosDef) :
    IsBiquadLyapunov (Pset vert) Pt (stack Ao + Bo * (D.Uiv T * Qx * P⁻¹)) := by
  have hP := hsol.posDef
  have hPt : Pt.PosDef := (hLMI (Classical.arbitrary ι)).fromBlocks_11.fromBlocks_22
  have hX0 : D.Xiv0 T * (Qx * P⁻¹ * Pt) = Pt := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hsol.1, Matrix.mul_assoc, hP.mul_inv_cancel_left]
  have h := proposition5 hsys vert h0 hS hγ hW hX0 hτ hLMI
  have hK : D.Uiv T * (Qx * P⁻¹ * Pt) * Pt⁻¹ = D.Uiv T * Qx * P⁻¹ := by
    simp only [Matrix.mul_assoc, hPt.mul_inv_cancel_right]
  rwa [hK] at h

/-- Feasibility for the SDP (37) with its LMI constraint replaced by `Λ(𝗉ʲ) ≻ 0`, eq. (42) (use (ii)
of Proposition 5). The constraints are jointly linear in `(𝐐_x, 𝐏, τ)`. -/
def SDP42Feasible {ι : Type*} (vert : ι → s → ℝ) (X1 : Matrix n (m ⊕ s × n) ℝ)
    (X0 : Matrix (s × n) (m ⊕ s × n) ℝ) (S : Matrix (m ⊕ s × n) (m ⊕ s × n) ℝ)
    (Qx Qr : Matrix (m ⊕ s × n) (s × n) ℝ) (P : Matrix (s × n) (s × n) ℝ) (τ γ : ℝ) : Prop :=
  X0 * Qx = P ∧ X0 * Qr = 0 ∧ ∀ j, (LMI42 P (vert j) X1 Qx S τ γ).PosDef

/-- **Use (ii) of Proposition 5**, robust synthesis: the gain computed from a solution of the SDP
(37) with the LMI constraint replaced by (42) is stabilizing. -/
theorem proposition5_synthesis (hsys : IsTraj Ao Bo D) {T : ℕ} {ι : Type*} [Nonempty ι]
    (vert : ι → s → ℝ) (h0 : (0 : s → ℝ) ∉ Pset vert)
    {S : Matrix (m ⊕ s × n) (m ⊕ s × n) ℝ} (hS : S.PosDef) {γ : ℝ} (hγ : 0 ≤ γ)
    (hW : (D.Wiv T Ao * S⁻¹) * (D.Wiv T Ao * S⁻¹)ᵀ ≤ γ • (1 : Matrix n n ℝ))
    {Qx Qr : Matrix (m ⊕ s × n) (s × n) ℝ} {P : Matrix (s × n) (s × n) ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hsol : SDP42Feasible vert (D.Xiv1 T) (D.Xiv0 T) S Qx Qr P τ γ) :
    IsBiquadLyapunov (Pset vert) P (stack Ao + Bo * (D.Uiv T * Qx * P⁻¹)) :=
  proposition5 hsys vert h0 hS hγ hW hsol.1 hτ hsol.2.2

end

end LPVMRC
