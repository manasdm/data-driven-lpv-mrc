import LPVMRC.Proposition6

/-!
# The data-based bound (44) on `‖𝐀_o‖₂`

Paper, Section 5.2, after Proposition 6. Let `[B̂_o Â_o] = X̄ⁱᵛ₁(Σⁱᵛ_p)⁻¹` be the IV estimates, with
`Σⁱᵛ_p` nonsingular, `S = R^{1/2}`, and let `β_δ = ‖S(Σⁱᵛ_p)⁻¹‖₂σ_vκ_δ/√T` (`betaDelta`) satisfy
`β_δp̄ < 1`. On the event of Proposition 6 (the bound on `‖W̃‖₂` derived in its proof),

  `‖𝐀_o‖₂ ≤ α̂ := (‖Â_o‖₂ + β_δ) / (1 - β_δp̄)`                                          (44)

(`alphaHat`). Proof (as in the paper): `X̄ⁱᵛ₁ = [B_o 𝐀_o]Σⁱᵛ_p - W̄ⁱᵛ₀`, so the IV estimates satisfy
`[B̂_o Â_o] = [B_o 𝐀_o] - W̃S(Σⁱᵛ_p)⁻¹` (`ivEstimate_sub`); taking the last `ns` columns
(`Ahat_sub`, `norm_toCols₂_le`), the triangle inequality and the bound on `‖W̃‖₂` give
`‖𝐀_o‖₂ ≤ ‖Â_o‖₂ + ‖S(Σⁱᵛ_p)⁻¹‖₂(σ_v/√T)κ_δ(‖𝐀_o‖₂p̄ + 1)`, and collecting the terms in `‖𝐀_o‖₂`
gives (44).

* `bound_Ao`: the deterministic statement: if `‖W̃‖₂ ≤ ν(‖𝐀_o‖₂p̄ + 1)` and `‖S(Σⁱᵛ_p)⁻¹‖₂νp̄ < 1`,
  then `‖𝐀_o‖₂ ≤ (‖Â_o‖₂ + ‖S(Σⁱᵛ_p)⁻¹‖₂ν)/(1 - ‖S(Σⁱᵛ_p)⁻¹‖₂νp̄)`, for any `ν` and `p̄`;
* `bound_Ao_gauss`: with `ν = ν_δ = σ_vκ_δ/√T` (so that `‖S(Σⁱᵛ_p)⁻¹‖₂ν_δ = β_δ`), the probability
  that `β_δp̄ < 1` holds but (44) fails is at most `δ`;
* `gamma_of_bound_Ao`: the last statement of Section 5.2: as (44) holds on the same event as
  Proposition 6, `γ_δ` of (43) computed with the data-based `α̂` of (44) satisfies Assumption 4, i.e.,
  the probability that `β_δp̄ < 1` holds but `W̃W̃ᵀ ⪯ γ_δIₙ` fails is at most `δ`.

No hypothesis beyond those of the paper is used (the Gaussian-matrix bound enters through
Proposition 6).
-/

open Matrix MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace LPVMRC

noncomputable section

variable {n m s : Type*} [Fintype n] [Fintype m] [Fintype s]
  [DecidableEq n] [DecidableEq m] [DecidableEq s]
  {Ao : s → Matrix n n ℝ} {Bo : Matrix n m ℝ} {D : Signals n m s}

/-- Selecting columns does not increase the spectral norm: `‖M.toCols₂‖₂ ≤ ‖M‖₂`. -/
lemma norm_toCols₂_le {a b c : Type*} [Fintype a] [Fintype b] [Fintype c] [DecidableEq a]
    [DecidableEq b] [DecidableEq c] (M : Matrix a (b ⊕ c) ℝ) : ‖M.toCols₂‖ ≤ ‖M‖ := by
  refine opNorm_le_of (norm_nonneg _) fun x => ?_
  have h1 : M.toCols₂ *ᵥ x = M *ᵥ Sum.elim (0 : b → ℝ) x := by
    ext i
    simp [mulVec, dotProduct, toCols₂, Fintype.sum_sum_type]
  have h2 : vnorm (Sum.elim (0 : b → ℝ) x) = vnorm x := by
    have : vnorm (Sum.elim (0 : b → ℝ) x) ^ 2 = vnorm x ^ 2 := by
      rw [vnorm_sq, vnorm_sq]
      simp [dotProduct, Fintype.sum_sum_type]
    exact (pow_left_inj₀ (vnorm_nonneg _) (vnorm_nonneg _) two_ne_zero).mp this
  rw [h1, ← h2]
  exact vnorm_mulVec_le M _

/-- The IV estimates `[B̂_o Â_o] = X̄ⁱᵛ₁ (Σⁱᵛ_p)⁻¹` (Section 5.2). -/
def ivEstimate (D : Signals n m s) (T : ℕ) : Matrix n (m ⊕ s × n) ℝ := D.Xiv1 T * (D.Sigiv T)⁻¹

/-- `Â_o`, the last `ns` columns of the IV estimates. -/
def Ahat (D : Signals n m s) (T : ℕ) : Matrix n (s × n) ℝ := (ivEstimate D T).toCols₂

/-- `[B̂_o Â_o] - [B_o 𝐀_o] = -W̄ⁱᵛ₀ (Σⁱᵛ_p)⁻¹ = -W̃S(Σⁱᵛ_p)⁻¹` (Section 5.2). -/
lemma ivEstimate_sub (hsys : IsTraj Ao Bo D) (T : ℕ) (hSig : IsUnit (D.Sigiv T)) :
    ivEstimate D T - fromCols Bo (stack Ao) = -(D.Wiv T Ao * (D.Sigiv T)⁻¹) := by
  rw [ivEstimate, Xiv1_eq hsys, Matrix.sub_mul, Matrix.mul_assoc,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hSig), Matrix.mul_one]
  abel

lemma Ahat_sub (hsys : IsTraj Ao Bo D) (T : ℕ) (hSig : IsUnit (D.Sigiv T)) :
    Ahat D T - stack Ao = -(D.Wiv T Ao * (D.Sigiv T)⁻¹).toCols₂ := by
  ext i j
  have := congrFun (congrFun (ivEstimate_sub hsys T hSig) i) (Sum.inr j)
  simpa [Ahat] using this

/-- **Bound (44)**, deterministic form: if `‖W̃‖₂ ≤ ν(‖𝐀_o‖₂p̄ + 1)` and `‖S(Σⁱᵛ_p)⁻¹‖₂νp̄ < 1`, then
`‖𝐀_o‖₂ ≤ (‖Â_o‖₂ + ‖S(Σⁱᵛ_p)⁻¹‖₂ν)/(1 - ‖S(Σⁱᵛ_p)⁻¹‖₂νp̄)`; with `ν = ν_δ` this is (44). -/
theorem bound_Ao (hsys : IsTraj Ao Bo D) {T : ℕ} (hSig : IsUnit (D.Sigiv T))
    {S : Matrix (m ⊕ s × n) (m ⊕ s × n) ℝ} (hS : S.PosDef) {ν pbar : ℝ}
    (hW : ‖D.Wiv T Ao * S⁻¹‖ ≤ ν * (‖stack Ao‖ * pbar + 1))
    (hκ : ‖S * (D.Sigiv T)⁻¹‖ * ν * pbar < 1) :
    ‖stack Ao‖ ≤ (‖Ahat D T‖ + ‖S * (D.Sigiv T)⁻¹‖ * ν) /
      (1 - ‖S * (D.Sigiv T)⁻¹‖ * ν * pbar) := by
  set κ := ‖S * (D.Sigiv T)⁻¹‖ with hκdef
  set a := ‖stack Ao‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg _
  have hκ0 : 0 ≤ κ := norm_nonneg _
  -- `Â_o - 𝐀_o` is a column block of `-W̃S(Σⁱᵛ_p)⁻¹`
  have hfac : D.Wiv T Ao * (D.Sigiv T)⁻¹ = (D.Wiv T Ao * S⁻¹) * (S * (D.Sigiv T)⁻¹) := by
    rw [Matrix.mul_assoc, hS.inv_mul_cancel_left]
  have herr : ‖Ahat D T - stack Ao‖ ≤ κ * (ν * (a * pbar + 1)) := by
    rw [Ahat_sub hsys T hSig, norm_neg]
    calc ‖(D.Wiv T Ao * (D.Sigiv T)⁻¹).toCols₂‖ ≤ ‖D.Wiv T Ao * (D.Sigiv T)⁻¹‖ :=
          norm_toCols₂_le _
      _ = ‖(D.Wiv T Ao * S⁻¹) * (S * (D.Sigiv T)⁻¹)‖ := by rw [hfac]
      _ ≤ ‖D.Wiv T Ao * S⁻¹‖ * κ := Matrix.l2_opNorm_mul _ _
      _ ≤ ν * (a * pbar + 1) * κ := by gcongr
      _ = κ * (ν * (a * pbar + 1)) := by ring
  have htri : a ≤ ‖Ahat D T‖ + κ * (ν * (a * pbar + 1)) := by
    calc a = ‖Ahat D T - (Ahat D T - stack Ao)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖Ahat D T‖ + ‖Ahat D T - stack Ao‖ := norm_sub_le _ _
      _ ≤ ‖Ahat D T‖ + κ * (ν * (a * pbar + 1)) := by gcongr
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- `β_δ = ‖S(Σⁱᵛ_p)⁻¹‖₂σ_vκ_δ/√T = ‖S(Σⁱᵛ_p)⁻¹‖₂ν_δ` (Section 5.2). -/
def betaDelta (D : Signals n m s) (T : ℕ) (S : Matrix (m ⊕ s × n) (m ⊕ s × n) ℝ) (σ δ : ℝ) : ℝ :=
  ‖S * (D.Sigiv T)⁻¹‖ * nuDelta n m s σ δ T

/-- The data-based bound `α̂ = (‖Â_o‖₂ + β_δ)/(1 - β_δp̄)`, eq. (44). -/
def alphaHat (D : Signals n m s) (T : ℕ) (S : Matrix (m ⊕ s × n) (m ⊕ s × n) ℝ)
    (σ δ pbar : ℝ) : ℝ :=
  (‖Ahat D T‖ + betaDelta D T S σ δ) / (1 - betaDelta D T S σ δ * pbar)

/-- **Bound (44)** under Assumption 1.IV: conditionally on the input, initial state, scheduling
signal and instruments (`D₀`), the probability that `β_δp̄ < 1` holds but `‖𝐀_o‖₂ ≤ α̂` of (44)
fails is at most `δ`: (44) holds whenever the bound on `‖W̃‖₂` of Proposition 6 holds. -/
theorem bound_Ao_gauss {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (D₀ : Signals n m s)
    (v : Ω → ℕ → n → ℝ) (hsys : IsTraj Ao Bo D₀) {T : ℕ} (hT : 0 < T) {σ δ : ℝ}
    {ι : Type*} {vert : ι → s → ℝ} {pb : s → ℝ} (hpb : ∀ j i, |vert j i| ≤ pb i)
    (hp : ∀ t : Fin T, D₀.p t ∈ Pset vert) {S : Matrix (m ⊕ s × n) (m ⊕ s × n) ℝ}
    (hS : S.PosDef) (hSS : S * S = D₀.Riv T) (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (g : Fin (T + 1) × n → Ω → ℝ) (hg : ∀ ω (κ : Fin (T + 1) × n), v ω κ.1 κ.2 = σ * g κ ω)
    (hgauss : IsStdGaussianIID μ g)
    (hvers : ∀ G : Ω → Matrix n (Fin T) ℝ, IsStdGaussianMatrix μ G → GaussMatrixBound μ G)
    (hSig : ∀ ω, IsUnit ((D₀.withNoise (v ω)).Sigiv T)) :
    μ {ω | betaDelta (D₀.withNoise (v ω)) T S σ δ * vnorm pb < 1 ∧
      ¬ ‖stack Ao‖ ≤ alphaHat (D₀.withNoise (v ω)) T S σ δ (vnorm pb)} ≤
      ENNReal.ofReal δ := by
  refine le_trans (measure_mono ?_)
    (proposition6_norm (Ao := Ao) μ D₀ v hT hpb hp hS hSS hσ hδ0 hδ1 g hg hgauss hvers)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  obtain ⟨hκ, hfail⟩ := hω
  intro hW
  have hsys' : IsTraj Ao Bo (D₀.withNoise (v ω)) := hsys
  exact hfail (bound_Ao hsys' (hSig ω) hS hW hκ)


/-- **Section 5.2, last statement**: as (44) holds on the same event as Proposition 6, `γ_δ` of (43)
computed with the data-based `α̂` of (44) satisfies Assumption 4 with probability at least `1 - δ`:
the probability that `β_δp̄ < 1` holds but `W̃W̃ᵀ ⪯ γ_δIₙ` fails is at most `δ`. -/
theorem gamma_of_bound_Ao {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (D₀ : Signals n m s)
    (v : Ω → ℕ → n → ℝ) (hsys : IsTraj Ao Bo D₀) {T : ℕ} (hT : 0 < T) {σ δ : ℝ}
    {ι : Type*} {vert : ι → s → ℝ} {pb : s → ℝ} (hpb : ∀ j i, |vert j i| ≤ pb i)
    (hp : ∀ t : Fin T, D₀.p t ∈ Pset vert) {S : Matrix (m ⊕ s × n) (m ⊕ s × n) ℝ}
    (hS : S.PosDef) (hSS : S * S = D₀.Riv T) (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (g : Fin (T + 1) × n → Ω → ℝ) (hg : ∀ ω (κ : Fin (T + 1) × n), v ω κ.1 κ.2 = σ * g κ ω)
    (hgauss : IsStdGaussianIID μ g)
    (hvers : ∀ G : Ω → Matrix n (Fin T) ℝ, IsStdGaussianMatrix μ G → GaussMatrixBound μ G)
    (hSig : ∀ ω, IsUnit ((D₀.withNoise (v ω)).Sigiv T)) :
    μ {ω | betaDelta (D₀.withNoise (v ω)) T S σ δ * vnorm pb < 1 ∧
      ¬ (((D₀.withNoise (v ω)).Wiv T Ao * S⁻¹) * ((D₀.withNoise (v ω)).Wiv T Ao * S⁻¹)ᵀ ≤
        gammaDelta n m s σ δ T (alphaHat (D₀.withNoise (v ω)) T S σ δ (vnorm pb)) (vnorm pb) •
          (1 : Matrix n n ℝ))} ≤ ENNReal.ofReal δ := by
  refine le_trans (measure_mono ?_)
    (proposition6_norm (Ao := Ao) μ D₀ v hT hpb hp hS hSS hσ hδ0 hδ1 g hg hgauss hvers)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  obtain ⟨hβ, hfail⟩ := hω
  intro hW
  apply hfail
  have hsys' : IsTraj Ao Bo (D₀.withNoise (v ω)) := hsys
  -- (44): `‖𝐀_o‖₂ ≤ α̂` on the event of Proposition 6
  have hα : ‖stack Ao‖ ≤ alphaHat (D₀.withNoise (v ω)) T S σ δ (vnorm pb) :=
    bound_Ao hsys' (hSig ω) hS hW hβ
  have hν := nuDelta_nonneg (n := n) (m := m) (s := s) (δ := δ) (T := T) hσ.le
  have h1 : ‖(D₀.withNoise (v ω)).Wiv T Ao * S⁻¹‖ ≤
      nuDelta n m s σ δ T * (alphaHat (D₀.withNoise (v ω)) T S σ δ (vnorm pb) * vnorm pb + 1) :=
    hW.trans (mul_le_mul_of_nonneg_left
      (by linarith [mul_le_mul_of_nonneg_right hα (vnorm_nonneg pb)]) hν)
  rw [gammaDelta_eq, ← mul_pow]
  exact mul_transpose_le_of_norm_le h1

end

end LPVMRC
