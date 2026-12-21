import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Matrix toolkit

General facts on real matrices that are used throughout the formalization:

* quadratic-form characterizations of `PosDef` / `PosSemidef` for real matrices;
* strict (positive definite) Schur complements, `posDef_fromBlocks₁₁_iff`,
  `posDef_fromBlocks₂₂_iff` (Mathlib only provides the semidefinite versions);
* the duality of the two Lyapunov inequalities, `lyap_dual`
  (`𝐏 - M𝐏Mᵀ ≻ 0 ⟹ 𝐏⁻¹ - Mᵀ𝐏⁻¹M ≻ 0`) and `lyap_dual_iff` (the equivalence (23) ⟺ (25));
* calculus for the Loewner order `A ≤ B :↔ (B - A).PosSemidef` (`open scoped MatrixOrder`);
* the spectral norm `‖A‖` (`open scoped Matrix.Norms.L2Operator`) and its relation with the
  Loewner order: `A Aᵀ ⪯ ‖A‖² I` and `A Aᵀ ⪯ c I ⟹ ‖A‖ ≤ √c`;
* the reduction of a matrix inequality that is affine (resp. concave) in a parameter to the
  vertices of a polytope, `posDef_on_convexHull` (resp. `posSemidef_on_convexHull`).

Everything in this file is proved; nothing is assumed.

Note: we import the needed parts of Mathlib rather than all of `Mathlib`. The latter contains
`CStarMatrix`, whose `HMul` default instance is otherwise picked for products of rectangular
matrices whose result type is not yet known, which breaks rewriting with the `Matrix` lemmas.
-/

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace LPVMRC

noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-! ## Quadratic forms -/

lemma isHermitian_iff_transpose {A : Matrix I I ℝ} : A.IsHermitian ↔ Aᵀ = A := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]

lemma posDef_of_quad {A : Matrix I I ℝ} (hA : Aᵀ = A)
    (h : ∀ x : I → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)) : A.PosDef :=
  PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_transpose.mpr hA) (by simpa using h)

lemma posSemidef_of_quad {A : Matrix I I ℝ} (hA : Aᵀ = A)
    (h : ∀ x : I → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x)) : A.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_transpose.mpr hA) (by simpa using h)

lemma _root_.Matrix.PosDef.quad_pos {A : Matrix I I ℝ} (hA : A.PosDef) {x : I → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (A *ᵥ x) := by
  simpa using hA.dotProduct_mulVec_pos hx

lemma _root_.Matrix.PosSemidef.quad_nonneg {A : Matrix I I ℝ} (hA : A.PosSemidef) (x : I → ℝ) :
    0 ≤ x ⬝ᵥ (A *ᵥ x) := by
  simpa using hA.dotProduct_mulVec_nonneg x

lemma _root_.Matrix.PosDef.transpose_eq {A : Matrix I I ℝ} (hA : A.PosDef) : Aᵀ = A :=
  isHermitian_iff_transpose.mp hA.isHermitian

lemma _root_.Matrix.PosSemidef.transpose_eq {A : Matrix I I ℝ} (hA : A.PosSemidef) : Aᵀ = A :=
  isHermitian_iff_transpose.mp hA.isHermitian

/-- `xᵀ (B C Bᵀ) x = (Bᵀx)ᵀ C (Bᵀx)`. -/
lemma quad_congr (B : Matrix I J ℝ) (C : Matrix J J ℝ) (x : I → ℝ) :
    x ⬝ᵥ ((B * C * Bᵀ) *ᵥ x) = (Bᵀ *ᵥ x) ⬝ᵥ (C *ᵥ (Bᵀ *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

/-- `xᵀ (Bᵀ C B) x = (Bx)ᵀ C (Bx)`. -/
lemma quad_congr' (B : Matrix J I ℝ) (C : Matrix J J ℝ) (x : I → ℝ) :
    x ⬝ᵥ ((Bᵀ * C * B) *ᵥ x) = (B *ᵥ x) ⬝ᵥ (C *ᵥ (B *ᵥ x)) := by
  have := quad_congr Bᵀ C x
  rwa [transpose_transpose] at this

/-- `xᵀ (B Bᵀ) x = (Bᵀx)ᵀ(Bᵀx)`. -/
lemma quad_mul_transpose (B : Matrix I J ℝ) (x : I → ℝ) :
    x ⬝ᵥ ((B * Bᵀ) *ᵥ x) = (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

/-- `xᵀ (c I) x = c xᵀx`. -/
lemma quad_smul_one (c : ℝ) (x : I → ℝ) :
    x ⬝ᵥ ((c • (1 : Matrix I I ℝ)) *ᵥ x) = c * (x ⬝ᵥ x) := by
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]

/-! ## Congruence and Schur complements -/

lemma _root_.Matrix.PosDef.transpose_mul_mul {A : Matrix I I ℝ} (hA : A.PosDef) {B : Matrix I J ℝ}
    (hB : Function.Injective B.mulVec) : (Bᵀ * A * B).PosDef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same hB

lemma _root_.Matrix.PosSemidef.mul_mul_transpose {A : Matrix I I ℝ} (hA : A.PosSemidef) (B : Matrix J I ℝ) :
    (B * A * Bᵀ).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using hA.mul_mul_conjTranspose_same B

lemma posSemidef_mul_transpose_self (B : Matrix I J ℝ) : (B * Bᵀ).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose B

/-- The (1,1) block of a positive definite block matrix is positive definite. -/
lemma _root_.Matrix.PosDef.fromBlocks_11 {A : Matrix I I ℝ} {B : Matrix I J ℝ} {C : Matrix J I ℝ}
    {D : Matrix J J ℝ} (h : (fromBlocks A B C D).PosDef) : A.PosDef := by
  have := h.submatrix (e := (Sum.inl : I → I ⊕ J)) Sum.inl_injective
  convert this using 1
  ext i j
  simp

/-- The (2,2) block of a positive definite block matrix is positive definite. -/
lemma _root_.Matrix.PosDef.fromBlocks_22 {A : Matrix I I ℝ} {B : Matrix I J ℝ} {C : Matrix J I ℝ}
    {D : Matrix J J ℝ} (h : (fromBlocks A B C D).PosDef) : D.PosDef := by
  have := h.submatrix (e := (Sum.inr : J → I ⊕ J)) Sum.inr_injective
  convert this using 1
  ext i j
  simp

/-- Strict Schur complement with respect to the (2,2) block:
`[A B; Bᵀ D] ≻ 0 ↔ A - B D⁻¹ Bᵀ ≻ 0`, for `D ≻ 0`. -/
lemma posDef_fromBlocks₂₂_iff (A : Matrix I I ℝ) (B : Matrix I J ℝ) {D : Matrix J J ℝ}
    (hD : D.PosDef) : (fromBlocks A B Bᵀ D).PosDef ↔ (A - B * D⁻¹ * Bᵀ).PosDef := by
  have : Invertible D := hD.isUnit.invertible
  have hpsd := PosDef.fromBlocks₂₂ A B hD
  simp only [conjTranspose_eq_transpose_of_trivial] at hpsd
  have hdet : (fromBlocks A B Bᵀ D).det = D.det * (A - B * D⁻¹ * Bᵀ).det := by
    rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv]
  constructor
  · intro h
    have hS := hpsd.mp h.posSemidef
    rw [hS.posDef_iff_det_ne_zero]
    intro h0
    have := h.det_pos
    rw [hdet, h0, mul_zero] at this
    exact lt_irrefl _ this
  · intro h
    have hblk := hpsd.mpr h.posSemidef
    rw [hblk.posDef_iff_det_ne_zero, hdet]
    exact mul_ne_zero hD.det_pos.ne' h.det_pos.ne'

/-- Strict Schur complement with respect to the (1,1) block:
`[A B; Bᵀ D] ≻ 0 ↔ D - Bᵀ A⁻¹ B ≻ 0`, for `A ≻ 0`. -/
lemma posDef_fromBlocks₁₁_iff {A : Matrix I I ℝ} (B : Matrix I J ℝ) (D : Matrix J J ℝ)
    (hA : A.PosDef) : (fromBlocks A B Bᵀ D).PosDef ↔ (D - Bᵀ * A⁻¹ * B).PosDef := by
  have : Invertible A := hA.isUnit.invertible
  have hpsd := PosDef.fromBlocks₁₁ B D hA
  simp only [conjTranspose_eq_transpose_of_trivial] at hpsd
  have hdet : (fromBlocks A B Bᵀ D).det = A.det * (D - Bᵀ * A⁻¹ * B).det := by
    rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  constructor
  · intro h
    have hS := hpsd.mp h.posSemidef
    rw [hS.posDef_iff_det_ne_zero]
    intro h0
    have := h.det_pos
    rw [hdet, h0, mul_zero] at this
    exact lt_irrefl _ this
  · intro h
    have hblk := hpsd.mpr h.posSemidef
    rw [hblk.posDef_iff_det_ne_zero, hdet]
    exact mul_ne_zero hA.det_pos.ne' h.det_pos.ne'

lemma _root_.Matrix.PosDef.inv_inv {P : Matrix I I ℝ} (hP : P.PosDef) : P⁻¹⁻¹ = P :=
  nonsing_inv_nonsing_inv P ((isUnit_iff_isUnit_det P).mp hP.isUnit)

lemma _root_.Matrix.PosDef.self_mul_inv {P : Matrix I I ℝ} (hP : P.PosDef) : P * P⁻¹ = 1 :=
  mul_nonsing_inv P ((isUnit_iff_isUnit_det P).mp hP.isUnit)

lemma _root_.Matrix.PosDef.inv_mul_self {P : Matrix I I ℝ} (hP : P.PosDef) : P⁻¹ * P = 1 :=
  nonsing_inv_mul P ((isUnit_iff_isUnit_det P).mp hP.isUnit)

lemma _root_.Matrix.PosDef.inv_transpose {P : Matrix I I ℝ} (hP : P.PosDef) : (P⁻¹)ᵀ = P⁻¹ := by
  rw [transpose_nonsing_inv, hP.transpose_eq]

lemma _root_.Matrix.PosDef.mul_inv_cancel_left {P : Matrix I I ℝ} (hP : P.PosDef)
    (W : Matrix I J ℝ) : P * (P⁻¹ * W) = W := by
  rw [← Matrix.mul_assoc, hP.self_mul_inv, Matrix.one_mul]

lemma _root_.Matrix.PosDef.inv_mul_cancel_left {P : Matrix I I ℝ} (hP : P.PosDef)
    (W : Matrix I J ℝ) : P⁻¹ * (P * W) = W := by
  rw [← Matrix.mul_assoc, hP.inv_mul_self, Matrix.one_mul]

lemma _root_.Matrix.PosDef.mul_inv_cancel_right {P : Matrix I I ℝ} (hP : P.PosDef)
    (W : Matrix J I ℝ) : W * P * P⁻¹ = W := by
  rw [Matrix.mul_assoc, hP.self_mul_inv, Matrix.mul_one]

/-- Duality of the Lyapunov inequalities, obtained by two Schur complements as in the proof of
Proposition 2: `𝐏 ≻ 0`, `𝐏 - M 𝐏 Mᵀ ≻ 0` imply `𝐏⁻¹ - Mᵀ 𝐏⁻¹ M ≻ 0`. -/
lemma lyap_dual {P M : Matrix I I ℝ} (hP : P.PosDef) (h : (P - M * P * Mᵀ).PosDef) :
    (P⁻¹ - Mᵀ * P⁻¹ * M).PosDef := by
  have hPi : P⁻¹.PosDef := hP.inv
  have hblk : (fromBlocks P M Mᵀ P⁻¹).PosDef := by
    rw [posDef_fromBlocks₂₂_iff P M hPi, hP.inv_inv]
    exact h
  exact (posDef_fromBlocks₁₁_iff M P⁻¹ hP).mp hblk

/-- The two Lyapunov inequalities are equivalent (two Schur complements): for `𝐏 ≻ 0`,
`𝐏 - M 𝐏 Mᵀ ≻ 0 ↔ 𝐏⁻¹ - Mᵀ 𝐏⁻¹ M ≻ 0`, i.e., (23) ⟺ (25) in the paper. -/
lemma lyap_dual_iff {P M : Matrix I I ℝ} (hP : P.PosDef) :
    (P - M * P * Mᵀ).PosDef ↔ (P⁻¹ - Mᵀ * P⁻¹ * M).PosDef := by
  have hPi : P⁻¹.PosDef := hP.inv
  rw [← posDef_fromBlocks₁₁_iff M P⁻¹ hP, posDef_fromBlocks₂₂_iff P M hPi, hP.inv_inv]

/-! ## Loewner order -/

lemma loewner_congr {A B : Matrix I I ℝ} (h : A ≤ B) (C : Matrix J I ℝ) :
    C * A * Cᵀ ≤ C * B * Cᵀ := by
  rw [Matrix.le_iff] at h ⊢
  have := h.mul_mul_transpose C
  rwa [Matrix.mul_sub, Matrix.sub_mul] at this

lemma _root_.Matrix.PosDef.of_le {A B : Matrix I I ℝ} (hA : A.PosDef) (h : A ≤ B) : B.PosDef := by
  convert hA.add_posSemidef (Matrix.le_iff.mp h) using 1
  abel

lemma smul_le_smul_of_posSemidef {a b : ℝ} (hab : a ≤ b) {X : Matrix I I ℝ}
    (hX : X.PosSemidef) : a • X ≤ b • X := by
  rw [Matrix.le_iff, ← sub_smul]
  exact hX.smul (sub_nonneg.mpr hab)

lemma smul_le_smul_of_le {A B : Matrix I I ℝ} (h : A ≤ B) {c : ℝ} (hc : 0 ≤ c) :
    c • A ≤ c • B := by
  rw [Matrix.le_iff] at h ⊢
  rw [← smul_sub]
  exact h.smul hc

lemma zero_le_of_posSemidef {A : Matrix I I ℝ} (h : A.PosSemidef) : 0 ≤ A := by
  rw [Matrix.le_iff, sub_zero]; exact h

/-- Young's inequality for matrices: `(X - Y)(X - Y)ᵀ ⪯ 2XXᵀ + 2YYᵀ`. -/
lemma young_sub (X Y : Matrix I J ℝ) :
    (X - Y) * (X - Y)ᵀ ≤ (2 : ℝ) • (X * Xᵀ) + (2 : ℝ) • (Y * Yᵀ) := by
  rw [Matrix.le_iff]
  have h := posSemidef_mul_transpose_self (X + Y)
  convert h using 1
  simp only [transpose_add, transpose_sub, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
    Matrix.mul_sub, two_smul]
  abel

/-! ## Euclidean and spectral norms -/

/-- The Euclidean norm `‖x‖₂`. -/
def vnorm (x : I → ℝ) : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ I)‖

lemma vnorm_nonneg (x : I → ℝ) : 0 ≤ vnorm x := norm_nonneg _

lemma vnorm_sq (x : I → ℝ) : vnorm x ^ 2 = x ⬝ᵥ x := by
  rw [vnorm, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

lemma vnorm_add_le (x y : I → ℝ) : vnorm (x + y) ≤ vnorm x + vnorm y := by
  simpa only [vnorm, WithLp.toLp_add] using norm_add_le _ _

lemma vnorm_smul (c : ℝ) (x : I → ℝ) : vnorm (c • x) = |c| * vnorm x := by
  simp only [vnorm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

lemma vnorm_mulVec_le (A : Matrix I J ℝ) (x : J → ℝ) : vnorm (A *ᵥ x) ≤ ‖A‖ * vnorm x := by
  have := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 x)
  simpa [vnorm] using this

lemma opNorm_le_of {A : Matrix I J ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : J → ℝ, vnorm (A *ᵥ x) ≤ c * vnorm x) : ‖A‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  have := h x.ofLp
  simpa [vnorm, Matrix.toLpLin_apply] using this

lemma norm_transpose (A : Matrix I J ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact l2_opNorm_conjTranspose A

/-- `A Aᵀ ⪯ ‖A‖² I`. -/
lemma mul_transpose_le (A : Matrix I J ℝ) : A * Aᵀ ≤ (‖A‖ ^ 2) • (1 : Matrix I I ℝ) := by
  rw [Matrix.le_iff]
  refine posSemidef_of_quad ?_ fun x => ?_
  · simp [transpose_sub, transpose_mul]
  · have h1 := vnorm_mulVec_le Aᵀ x
    rw [norm_transpose] at h1
    have h2 := pow_le_pow_left₀ (vnorm_nonneg _) h1 2
    rw [mul_pow, vnorm_sq, vnorm_sq] at h2
    rw [sub_mulVec, dotProduct_sub, quad_mul_transpose, quad_smul_one]
    linarith

/-- `A Aᵀ ⪯ c I` with `c ≥ 0` implies `‖A‖₂ ≤ √c`. -/
lemma norm_le_of_mul_transpose_le {A : Matrix I J ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : A * Aᵀ ≤ c • (1 : Matrix I I ℝ)) : ‖A‖ ≤ √c := by
  rw [← norm_transpose]
  refine opNorm_le_of (Real.sqrt_nonneg c) fun x => ?_
  have hq := (Matrix.le_iff.mp h).quad_nonneg x
  rw [sub_mulVec, dotProduct_sub, quad_mul_transpose, quad_smul_one] at hq
  have : vnorm (Aᵀ *ᵥ x) ^ 2 ≤ (√c * vnorm x) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc, vnorm_sq, vnorm_sq]
    linarith
  exact (pow_le_pow_iff_left₀ (vnorm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg c) (vnorm_nonneg _)) two_ne_zero).mp this

/-- `‖A‖ ≤ a` implies `A Aᵀ ⪯ a² I`. -/
lemma mul_transpose_le_of_norm_le {A : Matrix I J ℝ} {a : ℝ} (h : ‖A‖ ≤ a) :
    A * Aᵀ ≤ (a ^ 2) • (1 : Matrix I I ℝ) :=
  (mul_transpose_le A).trans
    (smul_le_smul_of_posSemidef (pow_le_pow_left₀ (norm_nonneg _) h 2) PosSemidef.one)

/-! ## Reduction to the vertices of a polytope -/

/-- A matrix function that is affine in the parameter and positive definite at the points of
`V` is positive definite on the convex hull of `V`. -/
lemma posDef_on_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E] {V : Set E}
    (L : E → Matrix K K ℝ)
    (hL : ∀ p q : E, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      L (a • p + b • q) = a • L p + b • L q)
    (hV : ∀ v ∈ V, (L v).PosDef) : ∀ p ∈ convexHull ℝ V, (L p).PosDef := by
  have hconv : Convex ℝ {p | (L p).PosDef} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    rw [hL p q a b ha hb hab]
    rcases ha.lt_or_eq with ha' | ha'
    · exact (hp.smul ha').add_posSemidef (hq.posSemidef.smul hb)
    · subst ha'
      rw [zero_add] at hab
      subst hab
      simpa using hq
  exact fun p hp => convexHull_min hV hconv hp

/-- A matrix function that is concave (in the Loewner order) in the parameter and positive
semidefinite at the points of `V` is positive semidefinite on the convex hull of `V`. -/
lemma posSemidef_on_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E] {V : Set E}
    (L : E → Matrix K K ℝ)
    (hL : ∀ p q : E, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • L p + b • L q ≤ L (a • p + b • q))
    (hV : ∀ v ∈ V, (L v).PosSemidef) : ∀ p ∈ convexHull ℝ V, (L p).PosSemidef := by
  have hconv : Convex ℝ {p | (L p).PosSemidef} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    have h1 : (a • L p + b • L q).PosSemidef := (hp.smul ha).add (hq.smul hb)
    have h2 := Matrix.le_iff.mp (hL p q a b ha hb hab)
    convert h1.add h2 using 1
    abel
  exact fun p hp => convexHull_min hV hconv hp

/-- A matrix function that is concave (in the Loewner order) in the parameter and positive
definite at the points of `V` is positive definite on the convex hull of `V` (Step 4 of the proof
of Proposition 5). -/
lemma posDef_on_convexHull_of_concave {E : Type*} [AddCommGroup E] [Module ℝ E] {V : Set E}
    (L : E → Matrix K K ℝ)
    (hL : ∀ p q : E, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • L p + b • L q ≤ L (a • p + b • q))
    (hV : ∀ v ∈ V, (L v).PosDef) : ∀ p ∈ convexHull ℝ V, (L p).PosDef := by
  have hconv : Convex ℝ {p | (L p).PosDef} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    have h1 : (a • L p + b • L q).PosDef := by
      rcases ha.lt_or_eq with ha' | ha'
      · exact (hp.smul ha').add_posSemidef (hq.posSemidef.smul hb)
      · subst ha'
        rw [zero_add] at hab
        subst hab
        simpa using hq
    have h2 := Matrix.le_iff.mp (hL p q a b ha hb hab)
    convert h1.add_posSemidef h2 using 1
    abel
  exact fun p hp => convexHull_min hV hconv hp

/-- The Euclidean ball is convex: a bound on the norms of the vertices bounds the norm of every
point of the polytope. -/
lemma vnorm_le_of_mem_convexHull {V : Set (I → ℝ)} {r : ℝ} (hV : ∀ v ∈ V, vnorm v ≤ r)
    {p : I → ℝ} (hp : p ∈ convexHull ℝ V) : vnorm p ≤ r := by
  have hconv : Convex ℝ {p : I → ℝ | vnorm p ≤ r} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    calc vnorm (a • p + b • q) ≤ vnorm (a • p) + vnorm (b • q) := vnorm_add_le _ _
      _ = a * vnorm p + b * vnorm q := by
          rw [vnorm_smul, vnorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * r + b * r := by gcongr
      _ = r := by rw [← add_mul, hab, one_mul]
  exact convexHull_min hV hconv hp

end

end LPVMRC
