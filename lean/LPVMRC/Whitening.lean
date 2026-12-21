import LPVMRC.Basic

/-!
# The whitened noise-induced term, eq. (40)

Paper, Section 5. The noise enters the Lyapunov inequality (39) of the true closed loop (38) only
through the product `W̄ⁱᵛ₀𝐐_x`. Let `Φⁱᵛ_p` have full row rank, `R = Φⁱᵛ_p(Φⁱᵛ_p)ᵀ/T ≻ 0` (`D.Riv T`),
`S = R^{1/2}` and `W̃ = W̄ⁱᵛ₀S⁻¹`. Inserting `S⁻¹S = I` gives eq. (40),

  `W̄ⁱᵛ₀𝐐_x = W̄ⁱᵛ₀S⁻¹S𝐐_x = W̃(S𝐐_x)`   (`Wiv_mul_eq_whitened`; also `W̄ⁱᵛ₀ = W̃S`, `Wiv_eq_whitened_mul`),

and, as in the proof of Proposition 6 (Appendix B),

  `√T W̃ = W₀Ψ = 𝐀_oV₀(p)Ψ - V₁Ψ`,  `Ψ = T^{-1/2}(Φⁱᵛ_p)ᵀS⁻¹`,  `ΨᵀΨ = S⁻¹RS⁻¹ = I_{m+ns}`

(`whitened_eq`, `Psi_orthonormal`). The whitened form (41) of the Lyapunov inequality is in
`Proposition5.lean` (`closedLoop_whitened`, `proposition5_lyap41`), and the bound of Proposition 6
on `W̃` in `Proposition6.lean`.

`R^{1/2}` is represented by any `S ≻ 0` with `S S = R`; such an `S` exists (`exists_whitening`, via
Mathlib's continuous functional calculus), so this is not an assumption. Everything here is proved.
-/

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace LPVMRC

noncomputable section

variable {n m s : Type*} [Fintype n] [Fintype m] [Fintype s]
  [DecidableEq n] [DecidableEq m] [DecidableEq s]

/-- Every positive definite matrix has a positive definite square root (`CFC.sqrt`). -/
lemma exists_sqrt {I : Type*} [Fintype I] [DecidableEq I] {R : Matrix I I ℝ} (hR : R.PosDef) :
    ∃ S : Matrix I I ℝ, S.PosDef ∧ S * S = R := by
  have hSS : CFC.sqrt R * CFC.sqrt R = R := CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg
  refine ⟨CFC.sqrt R, ?_, hSS⟩
  have hS : (CFC.sqrt R).PosSemidef := (CFC.sqrt_nonneg R).posSemidef
  rw [hS.posDef_iff_det_ne_zero]
  intro h0
  have hdet : (CFC.sqrt R).det * (CFC.sqrt R).det = R.det := by rw [← det_mul, hSS]
  rw [h0, mul_zero] at hdet
  exact hR.det_pos.ne' hdet.symm

/-- Under Assumption 3 for `Φ`, `ΦΦᵀ ≻ 0`. -/
lemma PE.mul_transpose_posDef {r : Type*} [Fintype r] [DecidableEq r] {T : ℕ}
    {Φ : Matrix r (Fin T) ℝ} (h : PE Φ) : (Φ * Φᵀ).PosDef := by
  have h1 : (Φ * Φᵀ).rank = Fintype.card r := by rw [rank_self_mul_transpose]; exact h
  exact (posSemidef_mul_transpose_self Φ).posDef_iff_isUnit.mpr (isUnit_of_rank_eq_card h1)

lemma sqrt_inv_mul_self (T : ℕ) : (√(T : ℝ))⁻¹ * (√(T : ℝ))⁻¹ = (T : ℝ)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg T)]

variable {Ao : s → Matrix n n ℝ} {D : Signals n m s}

/-- If `Φⁱᵛ_p` has full row rank, `R = Φⁱᵛ_p(Φⁱᵛ_p)ᵀ/T ≻ 0` has a square root `S ≻ 0`. -/
lemma exists_whitening {T : ℕ} (hT : 0 < T) (hPE : PE (D.Phiiv T)) :
    ∃ S : Matrix (m ⊕ s × n) (m ⊕ s × n) ℝ, S.PosDef ∧ S * S = D.Riv T :=
  exists_sqrt (hPE.mul_transpose_posDef.smul (inv_pos.mpr (Nat.cast_pos.mpr hT)))

/-- `Ψ = T^{-1/2}(Φⁱᵛ_p)ᵀS⁻¹ ∈ ℝ^{T×(m+ns)}` (proof of Proposition 6, Appendix B). -/
def Signals.Psi (D : Signals n m s) (T : ℕ) (S : Matrix (m ⊕ s × n) (m ⊕ s × n) ℝ) :
    Matrix (Fin T) (m ⊕ s × n) ℝ :=
  (√(T : ℝ))⁻¹ • ((D.Phiiv T)ᵀ * S⁻¹)

/-- `ΨᵀΨ = S⁻¹RS⁻¹ = I_{m+ns}` (Appendix B): the columns of `Ψ` are orthonormal. -/
theorem Psi_orthonormal {T : ℕ} {S : Matrix (m ⊕ s × n) (m ⊕ s × n) ℝ} (hS : S.PosDef)
    (hSS : S * S = D.Riv T) : (D.Psi T S)ᵀ * D.Psi T S = 1 := by
  have hR : D.Riv T = (T : ℝ)⁻¹ • (D.Phiiv T * (D.Phiiv T)ᵀ) := rfl
  calc (D.Psi T S)ᵀ * D.Psi T S = S⁻¹ * ((T : ℝ)⁻¹ • (D.Phiiv T * (D.Phiiv T)ᵀ)) * S⁻¹ := by
        simp only [Signals.Psi, transpose_smul, transpose_mul, transpose_transpose,
          hS.inv_transpose, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sqrt_inv_mul_self,
          Matrix.mul_assoc]
    _ = S⁻¹ * (S * S) * S⁻¹ := by rw [← hR, hSS]
    _ = 1 := by rw [← Matrix.mul_assoc, hS.inv_mul_self, Matrix.one_mul, hS.self_mul_inv]

/-- Appendix B: `W̃ = W̄ⁱᵛ₀S⁻¹ = T^{-1/2}W₀Ψ`, i.e., `√T W̃ = 𝐀_oV₀(p)Ψ - V₁Ψ`. -/
theorem whitened_eq (D : Signals n m s) (T : ℕ) (Ao : s → Matrix n n ℝ)
    (S : Matrix (m ⊕ s × n) (m ⊕ s × n) ℝ) :
    D.Wiv T Ao * S⁻¹ = (√(T : ℝ))⁻¹ • (D.W0 T Ao * D.Psi T S) := by
  simp only [Signals.Wiv, cov, Signals.Psi, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    sqrt_inv_mul_self, Matrix.mul_assoc]

/-- `W̄ⁱᵛ₀ = W̃S`. -/
lemma Wiv_eq_whitened_mul {T : ℕ} {S : Matrix (m ⊕ s × n) (m ⊕ s × n) ℝ} (hS : S.PosDef) :
    D.Wiv T Ao = (D.Wiv T Ao * S⁻¹) * S := by
  rw [Matrix.mul_assoc, hS.inv_mul_self, Matrix.mul_one]

/-- Eq. (40), the insertion of `S⁻¹S = I` that defines the whitened term: `W̄ⁱᵛ₀𝐆 = W̃(S𝐆)`, with
`W̃ = W̄ⁱᵛ₀S⁻¹` (in the paper, `𝐆 = 𝐐_x`). -/
lemma Wiv_mul_eq_whitened {T : ℕ} {S : Matrix (m ⊕ s × n) (m ⊕ s × n) ℝ} (hS : S.PosDef)
    {k : Type*} [Fintype k] [DecidableEq k] (G : Matrix (m ⊕ s × n) k ℝ) :
    D.Wiv T Ao * G = (D.Wiv T Ao * S⁻¹) * (S * G) := by
  rw [Matrix.mul_assoc, hS.inv_mul_cancel_left]

end

end LPVMRC
