import LPVMRC.Proposition2

/-!
# Proposition 3 — the noise-free SDP (31)

Paper, Section 4.2. Let Assumption 3 hold for the noise-free data. Consider the SDP (31)

  `min ‖X̄⁰₁𝐐_x - 𝐀_M𝐏‖ + ‖X̄⁰₁𝐐_r - 𝐁_M𝐏‖`
  `s.t. X̄⁰₀𝐐_x = 𝐏,  X̄⁰₀𝐐_r = 0,  [𝐏, (𝗉ʲ⊗Iₙ)X̄⁰₁𝐐_x; ⋆, 𝐏] ≻ 0  ∀ j`.

(i) If some gain `𝐊̄_x` admits a biquadratic certificate `𝐏̄ ≻ 0`, i.e.,
`𝐏̄ - F_{p⁺}(𝐀_o + B_o𝐊̄_x)𝐏̄(⋆)ᵀ ≻ 0` for all `p⁺ ∈ ℙ` (proof of Proposition 3), then (31) is
feasible and, for every feasible `(𝐐_x, 𝐐_r, 𝐏)`, `𝐊_x = Ū₀𝐐_x𝐏⁻¹` is stabilizing (in the sense of
Proposition 2) — `proposition3_i`.

(ii) If the matching problem is feasible and the reference model admits a biquadratic certificate,
then (31) is feasible, its optimal value is zero (and attained), and the gains computed from any
optimal solution solve the matching problem — `proposition3_ii`.

We also prove that enforcing the LMI (28) for all `p⁺ ∈ ℙ` is equivalent to the vertex LMIs (29),
`LMI28_iff_LMI29`.

Formalization choices:
* the norm in the cost is an arbitrary function `nrm` with `nrm X ≥ 0` and `nrm X = 0 ↔ X = 0`
  (any norm, e.g. the Frobenius norm used in the code);
* the vertex set is nonempty (`[Nonempty ι]`) and `0 ∉ ℙ` (the standing assumption of Section 4.2).
No other hypothesis is added.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace LPVMRC

noncomputable section

variable {n m s : Type*} [Fintype n] [Fintype m] [Fintype s]
  [DecidableEq n] [DecidableEq m] [DecidableEq s] {ι : Type*}
  {Ao : s → Matrix n n ℝ} {Bo : Matrix n m ℝ} {D : Signals n m s}

/-! ## (28) ⟺ (29) -/

lemma LMI29_affine (X1 : Matrix n (m ⊕ s × n) ℝ) (P : Matrix (s × n) (s × n) ℝ)
    (Qx : Matrix (m ⊕ s × n) (s × n) ℝ) (p q : s → ℝ) (a b : ℝ) (hab : a + b = 1) :
    LMI29 X1 P Qx (a • p + b • q) = a • LMI29 X1 P Qx p + b • LMI29 X1 P Qx q := by
  have hP : P = a • P + b • P := by rw [← add_smul, hab, one_smul]
  simp only [LMI29, fromBlocks_smul, fromBlocks_add, Fp_affine]
  congr 1 <;>
    first
    | exact hP
    | simp only [Matrix.add_mul, Matrix.smul_mul, transpose_add, transpose_smul]

/-- The LMI (28) holds for all `p⁺ ∈ ℙ` iff the LMIs (29) hold at the vertices of `ℙ`. -/
theorem LMI28_iff_LMI29 (X1 : Matrix n (m ⊕ s × n) ℝ) (P : Matrix (s × n) (s × n) ℝ)
    (Qx : Matrix (m ⊕ s × n) (s × n) ℝ) (vert : ι → s → ℝ) :
    (∀ p ∈ Pset vert, (LMI29 X1 P Qx p).PosDef) ↔ ∀ j, (LMI29 X1 P Qx (vert j)).PosDef := by
  constructor
  · exact fun h j => h _ (subset_convexHull ℝ _ (Set.mem_range_self j))
  · intro h
    exact posDef_on_convexHull (LMI29 X1 P Qx)
      (fun p q a b _ _ hab => LMI29_affine X1 P Qx p q a b hab)
      (by rintro _ ⟨j, rfl⟩; exact h j)

/-- Schur complement of (28): `[𝐏, F X₁𝐐_x; ⋆, 𝐏] ≻ 0 ↔ 𝐏 - F X₁𝐐_x𝐏⁻¹𝐐_xᵀX₁ᵀFᵀ ≻ 0`. -/
lemma LMI29_iff_schur {X1 : Matrix n (m ⊕ s × n) ℝ} {P : Matrix (s × n) (s × n) ℝ}
    {Qx : Matrix (m ⊕ s × n) (s × n) ℝ} {p : s → ℝ} (hP : P.PosDef) :
    (LMI29 X1 P Qx p).PosDef ↔ (P - Fp p * X1 * Qx * P⁻¹ * Qxᵀ * X1ᵀ * (Fp p)ᵀ).PosDef := by
  rw [LMI29, posDef_fromBlocks₂₂_iff _ _ hP]
  constructor <;> intro h <;> convert h using 2 <;> simp only [transpose_mul, Matrix.mul_assoc]

/-! ## Proposition 3 -/

/-- The construction of the proof of Proposition 3(i): from a gain `K̄_x` with biquadratic
certificate `𝐏̄` (`hbiq`), and an arbitrary `K̄_r`, a feasible point of (31) with
`X̄⁰₁𝐐_x = (𝐀_o + B_oK̄_x)𝐏̄` and `X̄⁰₁𝐐_r = B_oK̄_r𝐏̄`. -/
lemma feasible_of_biquad (hsys : IsTraj Ao Bo D) {T : ℕ} (hT : 0 < T) (hPE : PE (D.Phio T))
    (vert : ι → s → ℝ) (Kbar Krbar : Matrix m (s × n) ℝ) {Pbar : Matrix (s × n) (s × n) ℝ}
    (hPbar : Pbar.PosDef)
    (hbiq : ∀ p' ∈ Pset vert, (Pbar - Fp p' * (stack Ao + Bo * Kbar) * Pbar *
      (stack Ao + Bo * Kbar)ᵀ * (Fp p')ᵀ).PosDef) :
    ∃ Qx Qr : Matrix (m ⊕ s × n) (s × n) ℝ,
      SDPFeasible vert (D.Xobar1 T) (D.Xobar0 T) Qx Qr Pbar ∧
      D.Xobar1 T * Qx = (stack Ao + Bo * Kbar) * Pbar ∧ D.Xobar1 T * Qr = Bo * Krbar * Pbar := by
  have hSig : (D.Sigmao T).PosDef := hPE.cov_posDef hT
  -- the covariance parameterization (17) of `K̄_x, K̄_r`
  obtain ⟨Gx, eGx⟩ : ∃ Gx, D.Sigmao T * Gx = fromRows Kbar (1 : Matrix (s × n) (s × n) ℝ) :=
    ⟨_, hSig.mul_inv_cancel_left _⟩
  obtain ⟨Gr, eGr⟩ : ∃ Gr, D.Sigmao T * Gr = fromRows Krbar (0 : Matrix (s × n) (s × n) ℝ) :=
    ⟨_, hSig.mul_inv_cancel_left _⟩
  have hX1Gx : D.Xobar1 T * Gx = stack Ao + Bo * Kbar := by
    rw [Xobar1_eq hsys, Matrix.mul_assoc, eGx, fromCols_mul_fromRows, Matrix.mul_one, add_comm]
  have hX1Gr : D.Xobar1 T * Gr = Bo * Krbar := by
    rw [Xobar1_eq hsys, Matrix.mul_assoc, eGr, fromCols_mul_fromRows, Matrix.mul_zero, add_zero]
  have hX0Gx : D.Xobar0 T * Gx = 1 := by
    have h := eGx
    rw [Sigmao_eq, fromRows_mul] at h
    exact (fromRows_inj h).2
  have hX0Gr : D.Xobar0 T * Gr = 0 := by
    have h := eGr
    rw [Sigmao_eq, fromRows_mul] at h
    exact (fromRows_inj h).2
  refine ⟨Gx * Pbar, Gr * Pbar, ⟨?_, ?_, fun j => ?_⟩, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, hX0Gx, Matrix.one_mul]
  · rw [← Matrix.mul_assoc, hX0Gr, Matrix.zero_mul]
  · rw [LMI29_iff_schur hPbar]
    convert hbiq (vert j) (subset_convexHull ℝ _ (Set.mem_range_self j)) using 2
    rw [← hX1Gx]
    simp only [transpose_mul, hPbar.transpose_eq, Matrix.mul_assoc, hPbar.mul_inv_cancel_left]
  · rw [← Matrix.mul_assoc, hX1Gx]
  · rw [← Matrix.mul_assoc, hX1Gr]

/-- Any feasible point of (31) gives a stabilizing gain `𝐊_x = Ū₀𝐐_x𝐏⁻¹`
(second claim of Proposition 3(i)). -/
lemma stable_of_feasible (hsys : IsTraj Ao Bo D) {T : ℕ} (vert : ι → s → ℝ) [Nonempty ι]
    (h0 : (0 : s → ℝ) ∉ Pset vert) {Qx Qr : Matrix (m ⊕ s × n) (s × n) ℝ}
    {P : Matrix (s × n) (s × n) ℝ}
    (hfeas : SDPFeasible vert (D.Xobar1 T) (D.Xobar0 T) Qx Qr P) :
    IsBiquadLyapunov (Pset vert) P (stack Ao + Bo * (D.Uobar0 T * Qx * P⁻¹)) := by
  obtain ⟨hX0, -, hLMI⟩ := hfeas
  have hP : P.PosDef := (hLMI (Classical.arbitrary ι)).fromBlocks_11
  have hcl : stack Ao + Bo * (D.Uobar0 T * Qx * P⁻¹) = D.Xobar1 T * Qx * P⁻¹ := by
    rw [Xobar1_mul hsys, hX0, Matrix.add_mul, hP.mul_inv_cancel_right, Matrix.mul_assoc Bo,
      add_comm]
  rw [hcl]
  refine proposition2_Q h0 hP (D.Xobar1 T) Qx fun p' hp' => ?_
  exact (LMI29_iff_schur hP).mp ((LMI28_iff_LMI29 _ _ _ vert).mpr hLMI p' hp')

/-- **Proposition 3 (i).** -/
theorem proposition3_i (hsys : IsTraj Ao Bo D) {T : ℕ} (hT : 0 < T) (hPE : PE (D.Phio T))
    (vert : ι → s → ℝ) [Nonempty ι] (h0 : (0 : s → ℝ) ∉ Pset vert)
    (hstab : ∃ (Kbar : Matrix m (s × n) ℝ) (Pbar : Matrix (s × n) (s × n) ℝ), Pbar.PosDef ∧
      ∀ p' ∈ Pset vert, (Pbar - Fp p' * (stack Ao + Bo * Kbar) * Pbar *
        (stack Ao + Bo * Kbar)ᵀ * (Fp p')ᵀ).PosDef) :
    (∃ Qx Qr P, SDPFeasible vert (D.Xobar1 T) (D.Xobar0 T) Qx Qr P) ∧
      ∀ Qx Qr P, SDPFeasible vert (D.Xobar1 T) (D.Xobar0 T) Qx Qr P →
        IsBiquadLyapunov (Pset vert) P (stack Ao + Bo * (D.Uobar0 T * Qx * P⁻¹)) := by
  constructor
  · obtain ⟨Kbar, Pbar, hPbar, hbiq⟩ := hstab
    obtain ⟨Qx, Qr, hfeas, -, -⟩ := feasible_of_biquad hsys hT hPE vert Kbar 0 hPbar hbiq
    exact ⟨Qx, Qr, Pbar, hfeas⟩
  · intro Qx Qr P hfeas
    exact stable_of_feasible hsys vert h0 hfeas

/-- The decision variables `(𝐐_x, 𝐐_r, 𝐏)` of the SDPs (31) and (37). -/
abbrev SDPVar (n m s : Type*) :=
  Matrix (m ⊕ s × n) (s × n) ℝ × Matrix (m ⊕ s × n) (s × n) ℝ × Matrix (s × n) (s × n) ℝ

/-- The feasible set of the SDP (31). -/
def feas31 (D : Signals n m s) (T : ℕ) (vert : ι → s → ℝ) : Set (SDPVar n m s) :=
  {z | SDPFeasible vert (D.Xobar1 T) (D.Xobar0 T) z.1 z.2.1 z.2.2}

/-- The cost of the SDP (31). -/
def cost31 (D : Signals n m s) (T : ℕ) (nrm : Matrix n (s × n) ℝ → ℝ)
    (AM BM : s → Matrix n n ℝ) (z : SDPVar n m s) : ℝ :=
  SDPCost nrm AM BM (D.Xobar1 T) z.1 z.2.1 z.2.2

/-- **Proposition 3 (ii).** -/
theorem proposition3_ii (hsys : IsTraj Ao Bo D) {T : ℕ} (hT : 0 < T) (hPE : PE (D.Phio T))
    (vert : ι → s → ℝ) [Nonempty ι] {AM BM : s → Matrix n n ℝ}
    (hmatch : ∃ Kx Kr : s → Matrix m n ℝ, Matching Ao Bo AM BM Kx Kr)
    (hrefLyap : ∃ PM : Matrix (s × n) (s × n) ℝ, PM.PosDef ∧
      ∀ p' ∈ Pset vert, (PM - Fp p' * stack AM * PM * (stack AM)ᵀ * (Fp p')ᵀ).PosDef)
    (nrm : Matrix n (s × n) ℝ → ℝ) (hnrm0 : ∀ X, 0 ≤ nrm X) (hnrm : ∀ X, nrm X = 0 ↔ X = 0) :
    (feas31 D T vert).Nonempty ∧ IsLeast (cost31 D T nrm AM BM '' feas31 D T vert) 0 ∧
      ∀ z ∈ feas31 D T vert, IsMinOn (cost31 D T nrm AM BM) (feas31 D T vert) z →
        Matching Ao Bo AM BM (unstack (D.Uobar0 T * z.1 * z.2.2⁻¹))
          (unstack (D.Uobar0 T * z.2.1 * z.2.2⁻¹)) := by
  obtain ⟨Kx, Kr, hK⟩ := hmatch
  have hK' := matching_iff_stack.mp hK
  obtain ⟨PM, hPM, hbiq⟩ := hrefLyap
  rw [← hK'.1] at hbiq
  obtain ⟨Qx, Qr, hfeas, hQx, hQr⟩ :=
    feasible_of_biquad hsys hT hPE vert (stack Kx) (stack Kr) hPM hbiq
  have hz : ((Qx, Qr, PM) : SDPVar n m s) ∈ feas31 D T vert := hfeas
  have hJ0 : cost31 D T nrm AM BM (Qx, Qr, PM) = 0 := by
    simp only [cost31, SDPCost]
    rw [hQx, hQr, hK'.1, hK'.2, sub_self, sub_self, (hnrm 0).mpr rfl, add_zero]
  have hnonneg : ∀ z, 0 ≤ cost31 D T nrm AM BM z := fun z => add_nonneg (hnrm0 _) (hnrm0 _)
  refine ⟨⟨_, hz⟩, ⟨⟨_, hz, hJ0⟩, ?_⟩, ?_⟩
  · rintro _ ⟨z, -, rfl⟩
    exact hnonneg z
  · rintro ⟨Qx', Qr', P'⟩ hzF hmin
    have hle : cost31 D T nrm AM BM (Qx', Qr', P') ≤ 0 :=
      (isMinOn_iff.mp hmin _ hz).trans_eq hJ0
    simp only [cost31, SDPCost] at hle
    have ha := hnrm0 (D.Xobar1 T * Qx' - stack AM * P')
    have hb := hnrm0 (D.Xobar1 T * Qr' - stack BM * P')
    have e1 : D.Xobar1 T * Qx' = stack AM * P' := sub_eq_zero.mp ((hnrm _).mp (by linarith))
    have e2 : D.Xobar1 T * Qr' = stack BM * P' := sub_eq_zero.mp ((hnrm _).mp (by linarith))
    have hzF' : SDPFeasible vert (D.Xobar1 T) (D.Xobar0 T) Qx' Qr' P' := hzF
    obtain ⟨hX0, hX0r, hLMI⟩ := hzF'
    have hP : P'.PosDef := (hLMI (Classical.arbitrary ι)).fromBlocks_11
    rw [matching_iff_stack, stack_unstack, stack_unstack]
    constructor
    · have h : D.Xobar1 T * Qx' * P'⁻¹ = stack Ao + Bo * (D.Uobar0 T * Qx' * P'⁻¹) := by
        rw [Xobar1_mul hsys, hX0, Matrix.add_mul, hP.mul_inv_cancel_right, Matrix.mul_assoc Bo,
          add_comm]
      rw [← h, e1, hP.mul_inv_cancel_right]
    · have h : D.Xobar1 T * Qr' * P'⁻¹ = Bo * (D.Uobar0 T * Qr' * P'⁻¹) := by
        rw [Xobar1_mul hsys, hX0r, Matrix.mul_zero, add_zero, Matrix.mul_assoc]
      rw [← h, e2, hP.mul_inv_cancel_right]

end

end LPVMRC
