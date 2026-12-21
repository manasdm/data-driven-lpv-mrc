import LPVMRC.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Proposition 4 — consistency of the instrumental-variable matrices

Paper, Section 4.3. The IV matrices (36), `X̄ⁱᵛ₀ = X₀(p)(Φⁱᵛ_p)ᵀ/T` and `X̄ⁱᵛ₁ = X₁(Φⁱᵛ_p)ᵀ/T`,
satisfy (32): `lim X̄ⁱᵛ₀ = lim X̄⁰₀` and `lim X̄ⁱᵛ₁ = lim X̄⁰₁`, with probability one.

## What is proved and what is assumed

The proof in the paper (Appendix A) consists of two steps:

1. an exact algebraic decomposition of `X̄ⁱᵛ₀ - X̄⁰₀` and `X̄ⁱᵛ₁ - X̄⁰₁` into normalized
   cross-covariances between the noise and the noise-free signals / instruments — **proved** here
   (`Xiv0_sub_Xobar0`, `Xiv1_sub_Xobar1`);
2. the fact that these cross-covariances vanish as `T → ∞` with probability one, which in the
   paper follows from Ninness' strong law of large numbers (zero-mean white noise, independent of
   the input and of the noise of the instrumental experiment). This probabilistic step is
   **assumed**: it is the hypothesis `IVLimits` below, which collects the properties (35) of the
   instruments stated in the paper, together with the vanishing of the noise/input
   cross-covariances used in Appendix A ("the noise process is zero-mean and independent of `U₀`")
   and their analogues for `V₁` ("using similar arguments").

The result is stated in the rigorous form "the difference tends to zero" (`proposition4`), which
implies the paper's form (32) whenever the noise-free matrices have limits
(`proposition4_lim`). We also derive that `W̄ⁱᵛ₀ → 0` w.p. 1, as claimed after eq. (38).
-/

open Matrix Filter Topology MeasureTheory

set_option linter.unusedSectionVars false

namespace LPVMRC

noncomputable section

variable {n m s : Type*} [Fintype n] [Fintype m] [Fintype s]
  [DecidableEq n] [DecidableEq m] [DecidableEq s]

/-! ## Algebra -/

lemma cov_fromRows_right {a b c : Type*} {T : ℕ} (A : Matrix a (Fin T) ℝ)
    (B : Matrix b (Fin T) ℝ) (C : Matrix c (Fin T) ℝ) :
    cov A (fromRows B C) = fromCols (cov A B) (cov A C) := by
  ext i (j | j) <;> simp [cov, mul_apply]

lemma cov_add_right {a b : Type*} {T : ℕ} (A : Matrix a (Fin T) ℝ) (B B' : Matrix b (Fin T) ℝ) :
    cov A (B + B') = cov A B + cov A B' := by
  simp [cov, transpose_add, Matrix.mul_add, smul_add]

lemma X0p_eq (D : Signals n m s) (T : ℕ) : D.X0p T = D.Xo0p T + D.V0p T := by
  ext ik t
  simp [Signals.X0p, Signals.Xo0p, Signals.V0p, dmatP, Signals.x, kron, mul_add]

lemma Xiv0p_eq (D : Signals n m s) (T : ℕ) : D.Xiv0p T = D.Xo0p T + D.Vt0p T := by
  ext ik t
  simp [Signals.Xiv0p, Signals.Xo0p, Signals.Vt0p, dmatP, Signals.xiv, kron, mul_add]

lemma X1_eq (D : Signals n m s) (T : ℕ) : D.X1 T = D.Xo1 T + D.V1 T := by
  ext k t
  simp [Signals.X1, Signals.Xo1, Signals.V1, dmat, shift, Signals.x]

/-- `X̄ⁱᵛ₀ - X̄⁰₀ = (1/T)[V₀(p)U₀ᵀ, X⁰₀(p)Ṽ₀(p)ᵀ + V₀(p)Xⁱᵛ₀(p)ᵀ]` (Appendix A). -/
lemma Xiv0_sub_Xobar0 (D : Signals n m s) (T : ℕ) :
    D.Xiv0 T - D.Xobar0 T = fromCols (cov (D.V0p T) (D.U0 T))
      (cov (D.Xo0p T) (D.Vt0p T) + cov (D.V0p T) (D.Xiv0p T)) := by
  have hX := X0p_eq D T
  have hI := Xiv0p_eq D T
  simp only [Signals.Xiv0, Signals.Xobar0, Signals.Phiiv, Signals.Phio, cov_fromRows_right]
  rw [hX, hI]
  simp only [cov_add_left, cov_add_right]
  ext i (j | j) <;> (simp; try ring)

/-- `X̄ⁱᵛ₁ - X̄⁰₁ = (1/T)[V₁U₀ᵀ, X⁰₁Ṽ₀(p)ᵀ + V₁Xⁱᵛ₀(p)ᵀ]`. -/
lemma Xiv1_sub_Xobar1 (D : Signals n m s) (T : ℕ) :
    D.Xiv1 T - D.Xobar1 T = fromCols (cov (D.V1 T) (D.U0 T))
      (cov (D.Xo1 T) (D.Vt0p T) + cov (D.V1 T) (D.Xiv0p T)) := by
  have hX := X1_eq D T
  have hI := Xiv0p_eq D T
  simp only [Signals.Xiv1, Signals.Xobar1, Signals.Phiiv, Signals.Phio, cov_fromRows_right]
  rw [hX, hI]
  simp only [cov_add_left, cov_add_right]
  ext i (j | j) <;> (simp; try ring)

/-- `W̄ⁱᵛ₀ = 𝐀_o (1/T)[V₀(p)U₀ᵀ, V₀(p)Xⁱᵛ₀(p)ᵀ] - (1/T)[V₁U₀ᵀ, V₁Xⁱᵛ₀(p)ᵀ]`. -/
lemma Wiv_eq (D : Signals n m s) (T : ℕ) (Ao : s → Matrix n n ℝ) :
    D.Wiv T Ao = stack Ao * fromCols (cov (D.V0p T) (D.U0 T)) (cov (D.V0p T) (D.Xiv0p T)) -
      fromCols (cov (D.V1 T) (D.U0 T)) (cov (D.V1 T) (D.Xiv0p T)) := by
  rw [Signals.Wiv, Signals.W0, cov_sub_left, cov_mul_left, Signals.Phiiv, cov_fromRows_right,
    cov_fromRows_right]

/-! ## Limits -/

lemma tendsto_fromCols {α a b c : Type*} {l : Filter α} {A : α → Matrix a b ℝ}
    {B : α → Matrix a c ℝ} (hA : Tendsto A l (𝓝 0)) (hB : Tendsto B l (𝓝 0)) :
    Tendsto (fun x => fromCols (A x) (B x)) l (𝓝 0) := by
  -- the topology of `Matrix a b ℝ` is the product topology of `a → b → ℝ`
  have hA' : Tendsto (fun x => (A x : a → b → ℝ)) l (𝓝 (0 : a → b → ℝ)) := hA
  have hB' : Tendsto (fun x => (B x : a → c → ℝ)) l (𝓝 (0 : a → c → ℝ)) := hB
  show Tendsto (fun x => (fromCols (A x) (B x) : a → b ⊕ c → ℝ)) l (𝓝 (0 : a → b ⊕ c → ℝ))
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have hAi := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA' i)
  have hBi := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hB' i)
  rcases j with j | j
  · simpa using hAi j
  · simpa using hBi j

/-- **Assumed** (consequence of Ninness' strong law of large numbers, Appendix A): the normalized
cross-covariances between the noise of the first experiment (`V₀(p)`, `V₁`) and the input `U₀`,
the instruments `Xⁱᵛ₀(p)`, and between the noise-free signals and the noise `Ṽ₀(p)` of the
instrumental experiment, vanish as `T → ∞`. Fields `v0_iv`, `xo_w`, `xo1_w` are the properties
(35) of the paper. -/
structure IVLimits (D : Signals n m s) : Prop where
  v0_u : Tendsto (fun T => cov (D.V0p T) (D.U0 T)) atTop (𝓝 0)
  v0_iv : Tendsto (fun T => cov (D.V0p T) (D.Xiv0p T)) atTop (𝓝 0)
  xo_w : Tendsto (fun T => cov (D.Xo0p T) (D.Vt0p T)) atTop (𝓝 0)
  xo1_w : Tendsto (fun T => cov (D.Xo1 T) (D.Vt0p T)) atTop (𝓝 0)
  v1_u : Tendsto (fun T => cov (D.V1 T) (D.U0 T)) atTop (𝓝 0)
  v1_iv : Tendsto (fun T => cov (D.V1 T) (D.Xiv0p T)) atTop (𝓝 0)

/-- Proposition 4 for one realization: under `IVLimits`, `X̄ⁱᵛ₀ - X̄⁰₀ → 0` and
`X̄ⁱᵛ₁ - X̄⁰₁ → 0`. -/
theorem proposition4_of_limits {D : Signals n m s} (h : IVLimits D) :
    Tendsto (fun T => D.Xiv0 T - D.Xobar0 T) atTop (𝓝 0) ∧
      Tendsto (fun T => D.Xiv1 T - D.Xobar1 T) atTop (𝓝 0) := by
  constructor
  · simp only [Xiv0_sub_Xobar0]
    exact tendsto_fromCols h.v0_u (by simpa using h.xo_w.add h.v0_iv)
  · simp only [Xiv1_sub_Xobar1]
    exact tendsto_fromCols h.v1_u (by simpa using h.xo1_w.add h.v1_iv)

/-- **Proposition 4** (with probability one). The dataset is a random element `D ω` of a measure
space `(Ω, μ)`; `IVLimits` holds for almost every realization. -/
theorem proposition4 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (D : Ω → Signals n m s)
    (hlim : ∀ᵐ ω ∂μ, IVLimits (D ω)) :
    (∀ᵐ ω ∂μ, Tendsto (fun T => (D ω).Xiv0 T - (D ω).Xobar0 T) atTop (𝓝 0)) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun T => (D ω).Xiv1 T - (D ω).Xobar1 T) atTop (𝓝 0) :=
  ⟨hlim.mono fun _ h => (proposition4_of_limits h).1,
    hlim.mono fun _ h => (proposition4_of_limits h).2⟩

/-- Proposition 4 in the form (32): whenever the noise-free matrices `X̄⁰₀, X̄⁰₁` converge, the IV
matrices converge to the same limits, with probability one. -/
theorem proposition4_lim {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (D : Ω → Signals n m s)
    (hlim : ∀ᵐ ω ∂μ, IVLimits (D ω)) (L0 : Ω → Matrix (s × n) (m ⊕ s × n) ℝ)
    (L1 : Ω → Matrix n (m ⊕ s × n) ℝ)
    (hL : ∀ᵐ ω ∂μ, Tendsto (fun T => (D ω).Xobar0 T) atTop (𝓝 (L0 ω)) ∧
      Tendsto (fun T => (D ω).Xobar1 T) atTop (𝓝 (L1 ω))) :
    ∀ᵐ ω ∂μ, Tendsto (fun T => (D ω).Xiv0 T) atTop (𝓝 (L0 ω)) ∧
      Tendsto (fun T => (D ω).Xiv1 T) atTop (𝓝 (L1 ω)) := by
  filter_upwards [hlim, hL] with ω h hL
  obtain ⟨h0, h1⟩ := proposition4_of_limits h
  constructor
  · simpa using h0.add hL.1
  · simpa using h1.add hL.2

/-- The noise-induced term of eq. (38) vanishes, `W̄ⁱᵛ₀ → 0` w.p. 1 (Section 4.3). -/
theorem Wiv_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (D : Ω → Signals n m s) (Ao : s → Matrix n n ℝ) (hlim : ∀ᵐ ω ∂μ, IVLimits (D ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun T => (D ω).Wiv T Ao) atTop (𝓝 0) := by
  filter_upwards [hlim] with ω h
  simp only [Wiv_eq]
  have h1 := tendsto_fromCols h.v0_u h.v0_iv
  have h2 := tendsto_fromCols h.v1_u h.v1_iv
  have hmul : Tendsto (fun T => stack Ao * fromCols (cov ((D ω).V0p T) ((D ω).U0 T))
      (cov ((D ω).V0p T) ((D ω).Xiv0p T))) atTop (𝓝 0) := by
    have hc : Continuous fun X : Matrix (s × n) (m ⊕ s × n) ℝ => stack Ao * X :=
      continuous_const.matrix_mul continuous_id
    have h := (hc.tendsto 0).comp h1
    rw [Matrix.mul_zero] at h
    exact h
  have h := hmul.sub h2
  rw [sub_zero] at h
  exact h

end

end LPVMRC
