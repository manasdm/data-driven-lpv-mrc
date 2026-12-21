import LPVMRC.Basic

/-!
# Proposition 2 — data-based Lyapunov condition with a biquadratic Lyapunov function

Paper, Section 4.2. For the LPV closed loop `x⁺ = 𝒜 F_p x` (in the paper `𝒜 = X̄⁰₁ 𝐆_x`) and
`𝒱(x,p) = xᵀ F_pᵀ 𝐏⁻¹ F_p x`, eq. (22), with `𝐏 ≻ 0`: if

  `𝐏 - F_{p⁺} 𝒜 𝐏 𝒜ᵀ F_{p⁺}ᵀ ≻ 0`  for all `p⁺ ∈ ℙ`,                               (23)

then `𝒱(x,p) - 𝒱(x⁺,p⁺) > 0` for all `x ≠ 0` and all `p, p⁺ ∈ ℙ` (and `𝒱(x,p) > 0`).

As in the paper (Section 4.2), the standing assumption `0 ∉ ℙ` is used, so that `F_p x ≠ 0` for
`x ≠ 0`. The result is stated for an arbitrary closed-loop matrix `𝒜`, as it is used in the
paper (proofs of Propositions 3 and 5). `proposition2_Q` is the form used with `𝒜 = X 𝐐 𝐏⁻¹`.

No hypothesis beyond those of the paper is used.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace LPVMRC

noncomputable section

variable {n s : Type*} [Fintype n] [Fintype s] [DecidableEq n] [DecidableEq s]

/-- **Proposition 2.** -/
theorem proposition2 {S : Set (s → ℝ)} (h0 : (0 : s → ℝ) ∉ S)
    {P : Matrix (s × n) (s × n) ℝ} (hP : P.PosDef) (Acl : Matrix n (s × n) ℝ)
    (hLMI : ∀ p' ∈ S, (P - Fp p' * Acl * P * Aclᵀ * (Fp p')ᵀ).PosDef) :
    IsBiquadLyapunov S P Acl := by
  have hFx : ∀ x : n → ℝ, x ≠ 0 → ∀ p ∈ S, Fp p *ᵥ x ≠ 0 := by
    intro x hx p hp
    rw [Fp_mulVec]
    exact kron_ne_zero (fun h => h0 (h ▸ hp)) hx
  refine ⟨hP, fun x hx p hp => hP.inv.quad_pos (hFx x hx p hp), ?_⟩
  intro x hx p hp p' hp'
  -- `𝐏 - M𝐏Mᵀ ≻ 0` with `M = F_{p⁺}𝒜` (two Schur complements give `𝐏⁻¹ - Mᵀ𝐏⁻¹M ≻ 0`)
  have h1 : (P - (Fp p' * Acl) * P * (Fp p' * Acl)ᵀ).PosDef := by
    convert hLMI p' hp' using 2
    simp only [transpose_mul, Matrix.mul_assoc]
  have h2 := (lyap_dual hP h1).quad_pos (hFx x hx p hp)
  rw [sub_mulVec, dotProduct_sub, quad_congr', ← mulVec_mulVec] at h2
  unfold lyapV
  rw [← mulVec_mulVec]
  linarith

/-- Proposition 2 for the closed-loop matrix `𝒜 = X 𝐐 𝐏⁻¹` (`𝐐 = 𝐐_x`), where (23) reads
`𝐏 - F_{p⁺} X 𝐐 𝐏⁻¹ 𝐐ᵀ Xᵀ F_{p⁺}ᵀ ≻ 0`. -/
theorem proposition2_Q {S : Set (s → ℝ)} (h0 : (0 : s → ℝ) ∉ S)
    {P : Matrix (s × n) (s × n) ℝ} (hP : P.PosDef) {r : Type*} [Fintype r]
    (X : Matrix n r ℝ) (Q : Matrix r (s × n) ℝ)
    (h : ∀ p' ∈ S, (P - Fp p' * X * Q * P⁻¹ * Qᵀ * Xᵀ * (Fp p')ᵀ).PosDef) :
    IsBiquadLyapunov S P (X * Q * P⁻¹) := by
  refine proposition2 h0 hP _ fun p' hp' => ?_
  convert h p' hp' using 2
  simp only [transpose_mul, hP.inv_transpose, Matrix.mul_assoc, hP.mul_inv_cancel_left]

end

end LPVMRC
