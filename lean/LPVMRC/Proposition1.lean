import LPVMRC.Basic

/-!
# Proposition 1 — data-based representation of the LPV closed loop

Paper, Section 3. Let `𝐆_x, 𝐆_r, 𝐆_v` satisfy the covariance parameterization (17),

  `[𝐊_x; I] = Σ_p 𝐆_x`,  `[𝐊_r; 0] = Σ_p 𝐆_r`,  `[𝐊_x; 0] = Σ_p 𝐆_v`

(under Assumption 3 they exist and are unique, `covariance_parameterization`). Then the closed
loop (6) of the LPV system (1) with the controller (4)–(5) is

  `xᵒ_{t+1} = (X̄₁ + W̄₀)𝐆_x F_{p_t} xᵒ_t + (X̄₁ + W̄₀)𝐆_r F_{p_t} r_t + (X̄₁ + W̄₀)𝐆_v F_{p_t} v_t`,

eq. (18), where `W̄₀ = 𝐀_o V̄₀ - V̄₁`.

In `proposition1` the closed loop is written exactly as in the paper: the plant (1),
`xᵒ_{t+1} = 𝒜_o(p_t) xᵒ_t + B_o u_t`, driven by the controller (4),
`u_t = 𝒦_x(p_t) x_t + 𝒦_r(p_t) r_t`, `x_t = xᵒ_t + v_t`, with `𝒦_x(p) = ∑ᵢ pⁱKⁱ_x`, eq. (5).
The dataset `D` used to build `X̄₁, Σ_p, W̄₀` and the closed-loop experiment are unrelated, apart
from sharing the (unknown) system matrices.

No hypothesis beyond those of the paper is used.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace LPVMRC

noncomputable section

variable {n m s : Type*} [Fintype n] [Fintype m] [Fintype s]
  [DecidableEq n] [DecidableEq m] [DecidableEq s]

/-- Existence and uniqueness of the covariance parameterization (17) under Assumption 3:
for every `𝐊 ∈ ℝ^{m×ns}` and `E ∈ {I, 0}` there is exactly one `𝐆` with `[𝐊; E] = Σ_p 𝐆`. -/
theorem covariance_parameterization {D : Signals n m s} {T : ℕ} (hT : 0 < T)
    (hPE : PE (D.Phi T)) (K : Matrix m (s × n) ℝ) (E : Matrix (s × n) (s × n) ℝ) :
    ∃! G : Matrix (m ⊕ s × n) (s × n) ℝ, fromRows K E = D.Sigma T * G := by
  have hSig : (D.Sigma T).PosDef := hPE.cov_posDef hT
  refine ⟨(D.Sigma T)⁻¹ * fromRows K E, ?_, ?_⟩
  · exact (hSig.mul_inv_cancel_left _).symm
  · intro G hG
    have hG' : fromRows K E = D.Sigma T * G := hG
    rw [hG', hSig.inv_mul_cancel_left]

/-- **Proposition 1** (data-based closed loop, eq. (18)). -/
theorem proposition1 {Ao : s → Matrix n n ℝ} {Bo : Matrix n m ℝ} {D : Signals n m s}
    (hsys : IsTraj Ao Bo D) (T : ℕ)
    {Kx Kr : s → Matrix m n ℝ} {Gx Gr Gv : Matrix (m ⊕ s × n) (s × n) ℝ}
    (hGx : fromRows (stack Kx) 1 = D.Sigma T * Gx)
    (hGr : fromRows (stack Kr) 0 = D.Sigma T * Gr)
    (hGv : fromRows (stack Kx) 0 = D.Sigma T * Gv)
    -- a closed-loop experiment: plant (1) with controller (4)
    (xo : ℕ → n → ℝ) (u : ℕ → m → ℝ) (p : ℕ → s → ℝ) (v r : ℕ → n → ℝ)
    (hplant : ∀ t, xo (t + 1) = lpv Ao (p t) *ᵥ xo t + Bo *ᵥ u t)
    (hctrl : ∀ t, u t = lpv Kx (p t) *ᵥ (xo t + v t) + lpv Kr (p t) *ᵥ r t) :
    ∀ t, xo (t + 1) =
      ((D.Xbar1 T + D.Wbar0 T Ao) * Gx * Fp (p t)) *ᵥ xo t +
      ((D.Xbar1 T + D.Wbar0 T Ao) * Gr * Fp (p t)) *ᵥ r t +
      ((D.Xbar1 T + D.Wbar0 T Ao) * Gv * Fp (p t)) *ᵥ v t := by
  have hM : D.Xbar1 T + D.Wbar0 T Ao = fromCols Bo (stack Ao) * D.Sigma T := by
    rw [Xbar1_eq hsys, sub_add_cancel]
  have h1 : (D.Xbar1 T + D.Wbar0 T Ao) * Gx = Bo * stack Kx + stack Ao := by
    rw [hM, Matrix.mul_assoc, ← hGx, fromCols_mul_fromRows, Matrix.mul_one]
  have h2 : (D.Xbar1 T + D.Wbar0 T Ao) * Gr = Bo * stack Kr := by
    rw [hM, Matrix.mul_assoc, ← hGr, fromCols_mul_fromRows, Matrix.mul_zero, add_zero]
  have h3 : (D.Xbar1 T + D.Wbar0 T Ao) * Gv = Bo * stack Kx := by
    rw [hM, Matrix.mul_assoc, ← hGv, fromCols_mul_fromRows, Matrix.mul_zero, add_zero]
  intro t
  rw [hplant t, hctrl t, h1, h2, h3, ← stack_mul_Fp, ← stack_mul_Fp, ← stack_mul_Fp]
  simp only [Matrix.add_mul, add_mulVec, mulVec_add, ← mulVec_mulVec]
  abel

end

end LPVMRC
