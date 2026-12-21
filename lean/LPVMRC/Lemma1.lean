import LPVMRC.Basic

/-!
# Lemma 1 — data-driven model-reference matching (noise-free data)

Paper, Section 4.1. For the noise-free system and under Assumption 3 for the noise-free data
(`rank Φ⁰_p = m + ns`), there are gains `{Kⁱ_x, Kⁱ_r}` satisfying the matching conditions (19)
if and only if there are `𝐆_x, 𝐆_r` satisfying (20):

  `X̄⁰₁ 𝐆_x = 𝐀_M`,  `X̄⁰₁ 𝐆_r = 𝐁_M`,  `X̄⁰₀ 𝐆_x = I`,  `X̄⁰₀ 𝐆_r = 0`.

Moreover the gains `𝐊_x = Ū₀ 𝐆_x`, `𝐊_r = Ū₀ 𝐆_r` render the closed loop equal to the
reference model (3): they satisfy (19) (`lemma1_gains`), and the closed-loop trajectory
coincides with that of the reference model for every scheduling and reference signal
(`lemma1_closedLoop`).

No hypothesis beyond those of the paper is used. (PE is only needed for the "only if" part.)
-/

open Matrix

set_option linter.unusedSectionVars false

namespace LPVMRC

noncomputable section

variable {n m s : Type*} [Fintype n] [Fintype m] [Fintype s]
  [DecidableEq n] [DecidableEq m] [DecidableEq s]
  {Ao : s → Matrix n n ℝ} {Bo : Matrix n m ℝ} {D : Signals n m s}

/-- The data-based matching conditions (20). -/
def DDMatching (D : Signals n m s) (T : ℕ) (AM BM : s → Matrix n n ℝ)
    (Gx Gr : Matrix (m ⊕ s × n) (s × n) ℝ) : Prop :=
  D.Xobar1 T * Gx = stack AM ∧ D.Xobar1 T * Gr = stack BM ∧
    D.Xobar0 T * Gx = 1 ∧ D.Xobar0 T * Gr = 0

/-- **Lemma 1**, second part: if (20) holds, the gains `𝐊_x = Ū₀ 𝐆_x`, `𝐊_r = Ū₀ 𝐆_r` satisfy the
matching conditions (19). -/
theorem lemma1_gains (hsys : IsTraj Ao Bo D) (T : ℕ) {AM BM : s → Matrix n n ℝ}
    {Gx Gr : Matrix (m ⊕ s × n) (s × n) ℝ} (h : DDMatching D T AM BM Gx Gr) :
    Matching Ao Bo AM BM (unstack (D.Uobar0 T * Gx)) (unstack (D.Uobar0 T * Gr)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [matching_iff_stack, stack_unstack, stack_unstack]
  constructor
  · rw [← h1, Xobar1_mul hsys, h3, Matrix.mul_one, add_comm]
  · rw [← h2, Xobar1_mul hsys, h4, Matrix.mul_zero, add_zero]

/-- **Lemma 1** (matching problem ⟺ data-based matching conditions (20)). -/
theorem lemma1 (hsys : IsTraj Ao Bo D) {T : ℕ} (hT : 0 < T) (hPE : PE (D.Phio T))
    (AM BM : s → Matrix n n ℝ) :
    (∃ Kx Kr : s → Matrix m n ℝ, Matching Ao Bo AM BM Kx Kr) ↔
      ∃ Gx Gr : Matrix (m ⊕ s × n) (s × n) ℝ, DDMatching D T AM BM Gx Gr := by
  constructor
  · rintro ⟨Kx, Kr, hK⟩
    rw [matching_iff_stack] at hK
    obtain ⟨hK1, hK2⟩ := hK
    have hSig : (D.Sigmao T).PosDef := hPE.cov_posDef hT
    obtain ⟨Gx, eGx⟩ : ∃ Gx, D.Sigmao T * Gx = fromRows (stack Kx) (1 : Matrix (s × n) (s × n) ℝ) :=
      ⟨_, hSig.mul_inv_cancel_left _⟩
    obtain ⟨Gr, eGr⟩ : ∃ Gr, D.Sigmao T * Gr = fromRows (stack Kr) (0 : Matrix (s × n) (s × n) ℝ) :=
      ⟨_, hSig.mul_inv_cancel_left _⟩
    refine ⟨Gx, Gr, ?_, ?_, ?_, ?_⟩
    · rw [Xobar1_eq hsys, Matrix.mul_assoc, eGx, fromCols_mul_fromRows, Matrix.mul_one, add_comm,
        hK1]
    · rw [Xobar1_eq hsys, Matrix.mul_assoc, eGr, fromCols_mul_fromRows, Matrix.mul_zero, add_zero,
        hK2]
    · have h := eGx
      rw [Sigmao_eq, fromRows_mul] at h
      exact (fromRows_inj h).2
    · have h := eGr
      rw [Sigmao_eq, fromRows_mul] at h
      exact (fromRows_inj h).2
  · rintro ⟨Gx, Gr, h⟩
    exact ⟨_, _, lemma1_gains hsys T h⟩

/-- **Lemma 1**, closed-loop part: with gains satisfying (19), the noise-free closed loop
`xᵒ_{t+1} = 𝒜_o(p_t)xᵒ_t + B_o u_t`, `u_t = 𝒦_x(p_t)xᵒ_t + 𝒦_r(p_t)r_t`, coincides with the
reference model (3), `x^d_{t+1} = 𝒜_M(p_t)x^d_t + ℬ_M(p_t)r_t`, from the same initial state. -/
theorem lemma1_closedLoop {AM BM : s → Matrix n n ℝ} {Kx Kr : s → Matrix m n ℝ}
    (hK : Matching Ao Bo AM BM Kx Kr) (p : ℕ → s → ℝ) (r : ℕ → n → ℝ)
    (xo xd : ℕ → n → ℝ) (u : ℕ → m → ℝ)
    (hplant : ∀ t, xo (t + 1) = lpv Ao (p t) *ᵥ xo t + Bo *ᵥ u t)
    (hctrl : ∀ t, u t = lpv Kx (p t) *ᵥ xo t + lpv Kr (p t) *ᵥ r t)
    (href : ∀ t, xd (t + 1) = lpv AM (p t) *ᵥ xd t + lpv BM (p t) *ᵥ r t)
    (h0 : xo 0 = xd 0) : ∀ t, xo t = xd t := by
  rw [matching_iff_stack] at hK
  obtain ⟨hK1, hK2⟩ := hK
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    rw [hplant t, hctrl t, href t, ← ih]
    simp only [← stack_mul_Fp]
    rw [← hK1, ← hK2]
    simp only [Matrix.add_mul, add_mulVec, mulVec_add, ← mulVec_mulVec, Matrix.mul_assoc]
    abel

end

end LPVMRC
