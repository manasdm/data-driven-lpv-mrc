# Lean 4 formalization of the main results

Machine-checked proofs, in [Lean 4](https://lean-lang.org) with [Mathlib](https://github.com/leanprover-community/mathlib4), of the main results of

> M. Mejari, M. Banitalebi Dehkordi, D. Piga,
> *Direct data-driven model-reference control for LPV systems with finite data stability verification*,
> Automatica, manuscript 25-1508, revision 2.

Equation, proposition and section numbers below are those of this version of the paper.

All main results (Propositions 1–6, Lemma 1 and the data-based bound (44)) are formalized, one file each. Every proof is complete: there is no `sorry`, and `#print axioms` reports only Lean's three standard axioms for every main theorem. Two results that the paper cites from the literature are not in Mathlib. They enter as **explicit hypotheses** of the theorems that use them (section [Assumed results](#assumed-results-hypotheses)).

## Quick start

1. Install [elan](https://github.com/leanprover/elan), the Lean version manager (see also <https://lean-lang.org/install/>). It reads `lean-toolchain` and installs Lean 4.34.1 automatically.
2. In this folder, run

   ```bash
   lake exe cache get     # downloads the prebuilt Mathlib v4.34.1 (several GB)
   lake build             # checks every proof
   ```

3. The build succeeds without errors, and the root file `LPVMRC.lean` prints, for every main theorem, a line such as

   ```
   'LPVMRC.proposition5' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```

   These are the three standard axioms of Lean and Mathlib. `sorryAx` would appear if a proof were unfinished. To print these lines again after a build, run `lake env lean LPVMRC.lean`.

To read the statements, open this folder in VS Code with the *Lean 4* extension and open a file of `LPVMRC/`. Hovering over a name shows its type. Every theorem has a comment that gives the corresponding statement of the paper.

The build creates a `.lake/` folder of several GB. It is excluded from the repository (`.gitignore`). If the repository is inside a synchronized folder (Dropbox, SWITCHdrive, …), build a copy outside it.

## Results

| Paper | File (`LPVMRC/…`) | Lean theorem(s) | Status |
|---|---|---|---|
| Prop. 1: data-based closed loop (18), covariance parameterization (17) | `Proposition1.lean` | `proposition1`, `covariance_parameterization` | proved |
| Lemma 1: matching ⟺ data-based matching (20); the gains `Ū₀𝐆` give the reference model | `Lemma1.lean` | `lemma1`, `lemma1_gains`, `lemma1_closedLoop` | proved |
| Prop. 2: Lyapunov condition (23) with the biquadratic `𝒱` (22) | `Proposition2.lean` | `proposition2` (+ `proposition2_Q`) | proved |
| Prop. 3: noise-free SDP (31): (i) feasibility and stability, (ii) zero optimum and matching; LMI (28) on `ℙ` ⟺ vertex LMIs (29) | `Proposition3.lean` | `proposition3_i`, `proposition3_ii`, `LMI28_iff_LMI29` | proved |
| Prop. 4: the IV matrices (36) converge w.p. 1 to the noise-free ones, (32); `W̄ⁱᵛ₀ → 0` | `Proposition4.lean` | `proposition4`, `proposition4_lim`, `Wiv_tendsto_zero` | proved, with the SLLN limits **assumed** (`IVLimits`) |
| Closed loop (38) of the IV design, `(𝐀_o + B_o𝐊_x)F_p = (X̄ⁱᵛ₁ + W̄ⁱᵛ₀)𝐐_x𝐏⁻¹F_p` | `Basic.lean` | `closedLoop_iv` | proved |
| Eq. (40): `W̄ⁱᵛ₀𝐐_x = W̃(S𝐐_x)`, whitened noise-induced term `W̃ = W̄ⁱᵛ₀S⁻¹`; Appendix B: `√T W̃ = 𝐀_oV₀(p)Ψ - V₁Ψ` with `ΨᵀΨ = I` | `Whitening.lean` | `Wiv_mul_eq_whitened`, `whitened_eq`, `Psi_orthonormal`, `exists_whitening` | proved |
| Prop. 5: LMI `Λ(𝗉ʲ) ≻ 0` (42) ⇒ (41) (equivalently (39)) for all `p⁺ ∈ ℙ`, and `𝐊_x = Ūⁱᵛ₀𝐐_x𝐏⁻¹` is stabilizing; its two uses: (i) a-posteriori certificate with a new Lyapunov matrix `𝐏̃`, (ii) robust synthesis | `Proposition5.lean` | `proposition5_lyap41`, `proposition5_lyap39`, `proposition5`, `proposition5_certificate`, `proposition5_synthesis`. Steps of the proof: `lyap_whitened` (Schur complement and splitting), `robust_of_LMIcore` (Young's inequality and Schur complement w.r.t. `τI`), `LMIcore_concave`, `Fp_mul_transpose_convex`, `Fp_mul_transpose_eq` (convexity); all together `proposition5_block` | proved |
| Prop. 6: for Gaussian noise, Assumption 4 holds with `γ_δ` of (43), with probability `≥ 1 - δ`, for any `α̂ ≥ ‖𝐀_o‖₂`; the bound `‖W̃‖₂ ≤ (σ_v/√T)κ_δ(‖𝐀_o‖₂p̄ + 1)` of its proof (Appendix B) | `Proposition6.lean` | `proposition6` (with `gammaDelta`, `kappaDelta`), `proposition6_norm` (+ `gauss_mul_le`, the property (B.2) of Gaussian matrices) | proved, with the Gaussian-matrix bound **assumed** (`GaussMatrixBound`) |
| Data-based bound (44): `‖𝐀_o‖₂ ≤ α̂ = (‖Â_o‖₂ + β_δ)/(1 - β_δp̄)` if `β_δp̄ < 1`, on the event of Prop. 6; and `γ_δ` computed with this `α̂` satisfies Assumption 4 w.p. `≥ 1 - δ` | `BoundAo.lean` | `bound_Ao` (deterministic), `bound_Ao_gauss`, `gamma_of_bound_Ao` (with `alphaHat`, `betaDelta`) | proved (via Prop. 6, hence with `GaussMatrixBound`) |

Supporting files:

- `LPVMRC/Matrix.lean`: strict Schur complements; the equivalence `𝐏 - M𝐏Mᵀ ≻ 0 ⟺ 𝐏⁻¹ - Mᵀ𝐏⁻¹M ≻ 0` of the two Lyapunov inequalities (23) and (25) (`lyap_dual`, `lyap_dual_iff`); Loewner-order calculus; spectral norm vs. Loewner order; and reduction to the vertices of a polytope, for affine and for Loewner-concave matrix functions (`posDef_on_convexHull`, `posDef_on_convexHull_of_concave`).
- `LPVMRC/Basic.lean`: the system, the data matrices, the data equations (10), (14) and the closed loop (38), the Lyapunov function (22), Assumption 3 and the SDP constraints.
- `LPVMRC.lean` imports everything and prints the axioms of each main theorem.

## Assumed results (hypotheses)

Only these two results are taken as hypotheses. Both are theorems from the literature cited by the paper that are not available in Mathlib. Both appear as explicit arguments of the theorems that use them, so they cannot be used by accident.

1. **Strong law of large numbers (Proposition 4)**, structure `IVLimits` in `Proposition4.lean`. It assumes that, as `T → ∞`, the following normalized cross-covariances vanish:
   - `V₀(p)U₀ᵀ/T`, `V₀(p)Xⁱᵛ₀(p)ᵀ/T`, `X⁰₀(p)Ṽ₀(p)ᵀ/T` and `X⁰₁Ṽ₀(p)ᵀ/T`. These are the properties (35) of the instruments together with "the noise is zero-mean and independent of `U₀`";
   - `V₁U₀ᵀ/T` and `V₁Xⁱᵛ₀(p)ᵀ/T` (the paper's "using similar arguments").

   In the paper these follow from Ninness' strong law of large numbers for white noise that is independent of the input and of the instrumental experiment (Appendix A). The theorem `proposition4` assumes `IVLimits` almost surely and proves the rest: the exact decomposition (`Xiv0_sub_Xobar0`, `Xiv1_sub_Xobar1`), the passage to the limit, the w.p. 1 statements, and `W̄ⁱᵛ₀ → 0` (stated after (38)).

2. **Largest singular value of a Gaussian matrix (Proposition 6 and the bound (44))**, `GaussMatrixBound` in `Proposition6.lean`, from Vershynin (2012), Corollary 5.35, cited in Appendix B, combined with the rotation invariance of the Gaussian distribution. For a random `d × T` matrix `G` with i.i.d. `𝒩(0,1)` entries and any fixed `Θ₀ ∈ ℝ^{T×k}` with orthonormal columns (`Θ₀ᵀΘ₀ = I`), the `d × k` matrix `GΘ₀` has i.i.d. `𝒩(0,1)` entries, and Corollary 5.35 gives `ℙ(‖GΘ₀‖₂ > √d + √k + t) ≤ 2exp(-t²/2)` for every `t ≥ 0`. This is the statement of `GaussMatrixBound μ G`. It enters as `hvers : ∀ G, IsStdGaussianMatrix μ G → GaussMatrixBound μ G`, together with the Gaussian part of Assumption 1.IV as `hgauss : IsStdGaussianIID μ g` (i.i.d. `𝒩(0,1)` entries `g = v/σ_v`). Everything else in the proof of Appendix B is proved: `√T W̃ = 𝐀_oV₀(p)Ψ - V₁Ψ` with `ΨᵀΨ = I` (`whitened_eq`, `Psi_orthonormal`); that `V₀/σ_v` and `V₁/σ_v` are standard Gaussian matrices (`isStdGaussianMatrix_G0`, `isStdGaussianMatrix_G1`); the block-row bound `‖V₀(p)Ψ‖₂ ≤ (∑ᵢ‖V₀ΔᵢΨ‖₂²)^{1/2}` (`norm_le_blockRows`, `blockRow_V0p_mul`); `‖ΔᵢΨ‖₂ ≤ p̄ᵢ` (`norm_diagonal_le`, `abs_le_of_mem_Pset`); the choice of `t`; and the union bound over the `s + 1` events. The property (B.2) of Gaussian matrices (for a fixed `Θ`, `‖GΘ‖₂ ≤ (√n + √(m+ns) + t)‖Θ‖₂` with probability at least `1 - 2exp(-t²/2)`) is `gauss_mul_le`: it is derived from `GaussMatrixBound` with the factorization `Θ = Θ₀(Θ₀ᵀΘ)`, the columns of `Θ₀` an orthonormal basis of the column space of `Θ` (`exists_isometry_factor`). This is why `GaussMatrixBound` is stated for every number of columns `k`. Here `k ≤ m + ns`, so `√k ≤ √(m+ns)`.

## Formalization choices

These are not extra assumptions on the mathematics. They are how the paper's objects are represented, and they matter when reading the statements.

- **Closed-loop stability** means what Proposition 2 certifies (`IsBiquadLyapunov S 𝐏 𝒜`): `𝐏 ≻ 0`, `𝒱(x,p) = xᵀF_pᵀ𝐏⁻¹F_px > 0`, and `𝒱(x⁺,p⁺) < 𝒱(x,p)` for all `x ≠ 0` and `p, p⁺ ∈ ℙ`, along `x⁺ = 𝒜F_px`. Propositions 3 and 5 conclude this for the **true** closed loop `𝐀_o + B_o𝐊_x`, where `𝐊_x` is computed from data. As in the paper, convergence of trajectories (e.g. exponential stability) is not derived from the Lyapunov decrease.
- **The data** come from signals on `ℕ` that satisfy the LPV dynamics (1) (`Signals`, `IsTraj`). The measured state is `x = xᵒ + v`. The instrumental experiment has the same `u`, `p` and initial condition, hence the same `xᵒ`, and its own noise `w` (`ṽ` in the paper). The data equation (10) is proved from (1), not assumed.
- **Standing assumptions of Section 4.2**: `0 ∉ ℙ` and a nonempty vertex set (`[Nonempty ι]`). They appear as hypotheses wherever they are used.
- **Solutions of the SDPs**: only feasibility is used (`SDPFeasible`: `X₀𝐐_x = 𝐏`, `X₀𝐐_r = 0`, the vertex LMIs). The cost norm in Proposition 3 is any `nrm` with `nrm ≥ 0` and `nrm X = 0 ↔ X = 0`; "optimal value zero" is `IsLeast (cost '' feasible) 0`.
- **Norms**: `‖·‖` on matrices is the spectral norm, and `vnorm` is the Euclidean norm. The entrywise bounds `p̄ᵢ` are a vector `pb` with `|𝗉ʲᵢ| ≤ pbᵢ` for all vertices (the paper's `p̄ᵢ = maxⱼ|𝗉ʲᵢ|` is one choice), and `p̄ = (∑ᵢp̄ᵢ²)^{1/2}` is `vnorm pb`. `bound_Ao` holds for any real `ν` and `p̄`.
- **Square root `S = R^{1/2}`**, `R = Φⁱᵛ_p(Φⁱᵛ_p)ᵀ/T` (`D.Riv T`): any `S ≻ 0` with `S S = R`. Existence is proved (`exists_sqrt`, `exists_whitening`, via Mathlib's `CFC.sqrt`). The matrix `Ψ = T^{-1/2}(Φⁱᵛ_p)ᵀS⁻¹` of Appendix B is `D.Psi T S`. Proposition 5 needs only `S ≻ 0`.
- **Proposition 4** is stated as "difference → 0". This implies the paper's form (32) whenever the noise-free limits exist (`proposition4_lim`).
- **Proposition 5** follows the paper's proof. The Lyapunov inequality (39) of the true closed loop (38) is the Schur complement, with respect to the (2,2) block, of `lyapBlock 𝐏 p (X̄ⁱᵛ₁ + W̄ⁱᵛ₀) 𝐐_x = [𝐏, F_p(X̄ⁱᵛ₁ + W̄ⁱᵛ₀)𝐐_x; ⋆, 𝐏] ≻ 0`, and (41) is (39) rewritten with (40) (`closedLoop_whitened`). `lyap_whitened` proves the splitting `lyapBlock 𝐏 p (X̄ⁱᵛ₁ + W̄ⁱᵛ₀) 𝐐_x = L₀ + EW̃D + (EW̃D)ᵀ`, with `L₀ = lyapBlock 𝐏 p X̄ⁱᵛ₁ 𝐐_x`, `E = Emat p`, `D = Dmat (S𝐐_x)`. Young's inequality with Assumption 4 and the Schur complement with respect to `τI`, at one scheduling point, are `robust_of_LMIcore`, stated for arbitrary matrices `X`, `W`, `𝐐`; it concludes the block inequality from `Λ(p) ≻ 0`. The passage from the vertices to `ℙ` uses the matrix convexity of `p ↦ F_pF_pᵀ = ppᵀ ⊗ Iₙ` (`Fp_mul_transpose_convex`, `Fp_mul_transpose_eq`), so that `Λ(p)` is Loewner-concave in `p` (`LMIcore_concave`), and `posDef_on_convexHull_of_concave`. Together they give the block inequality on `ℙ` (`proposition5_block`), hence (39) and (41) (`proposition5_lyap39`, `proposition5_lyap41`); stability then follows from Proposition 2 (`proposition2_Q`). The dual form (25) of the same inequality is `lyap25_iff_lyapBlock`.
- **The 3×3 block matrix `Λ(p)` of (42)** is written with block structure `((1, 2), 3)` (`LMI42`); it is the generic `LMIcore` with `X̄ⁱᵛ₁S⁻¹` and `S𝐐_x` in place of `X̄ⁱᵛ₁` and `𝐐_x` (`LMI42_eq`). `γ ≥ 0` is used. The certificate (i) is `proposition5` with `(𝐏, 𝐐_x)` replaced by `(𝐏̃, 𝐆_x𝐏̃)`, `𝐆_x = 𝐐_x𝐏⁻¹`, for a solution of (37) (`proposition5_certificate`); the synthesis (ii) is `proposition5_synthesis`, with the feasible set `SDP42Feasible`.
- **Proposition 6 and the bound (44)** are stated conditionally on the input, initial state, scheduling and instruments (`D₀`), with only the noise `v = σ_v g` random, exactly as in the paper's proof. The conclusion is "the probability of the complementary event is at most `δ`" (as an outer measure, so no measurability side conditions are needed). `proposition6` gives `W̃W̃ᵀ ⪯ γ_δI` with `γ_δ = (σ_v²/T)κ_δ²(α̂p̄ + 1)²` (`gammaDelta`) for any `α̂ ≥ ‖𝐀_o‖₂`; `proposition6_norm` is the bound on `‖W̃‖₂` of Appendix B, with `ν_δ = σ_vκ_δ/√T` (`nuDelta`, `nuDelta_eq`, `gammaDelta_eq`). For the data-based `α̂` of (44), which depends on the data, `gamma_of_bound_Ao` states the last claim of Section 5.2: the probability that `β_δp̄ < 1` but `W̃W̃ᵀ ⪯ γ_δI` fails is at most `δ`.

## Not formalized

Remark 1, the numerical case studies (Section 6), the convergence of the SDP solutions as `T → ∞` stated after Proposition 4 (which relies on standard regularity conditions of parametric optimization), and the comments after Proposition 5 on the convexity of the two uses in the decision variables.

## Dictionary

| Paper | Lean |
|---|---|
| `F_p = p ⊗ Iₙ`, `[A¹⋯Aˢ]`, `𝒜(p) = ∑pⁱAⁱ`, `p ⊗ x` | `Fp p`, `stack A`, `lpv A p`, `kron p x` |
| `ℙ = conv{𝗉ʲ}` | `Pset vert` |
| `U₀, X₀(p), X₁, V₀, V₁, V₀(p)`, noise-free `X⁰₀(p), X⁰₁` | `D.U0 T`, `D.X0p T`, `D.X1 T`, `D.V0 T`, `D.V1 T`, `D.V0p T`, `D.Xo0p T`, `D.Xo1 T` |
| `Φ_p`, `Φ⁰_p`, `Φⁱᵛ_p` | `D.Phi T`, `D.Phio T`, `D.Phiiv T` |
| `X̄₁, X̄₀, Ū₀, Σ_p`; noise-free `X̄⁰₁, X̄⁰₀, Σ⁰_p` | `D.Xbar1 T`, `D.Xbar0 T`, `D.Ubar0 T`, `D.Sigma T`; `D.Xobar1 T`, `D.Xobar0 T`, `D.Sigmao T` |
| `X̄ⁱᵛ₀, X̄ⁱᵛ₁, Ūⁱᵛ₀, Σⁱᵛ_p`, `R` | `D.Xiv0 T`, `D.Xiv1 T`, `D.Uiv T`, `D.Sigiv T`, `D.Riv T` |
| `W₀ = 𝐀_oV₀(p) - V₁`, `W̄₀`, `W̄ⁱᵛ₀`, `W̃ = W̄ⁱᵛ₀S⁻¹`, `Ψ` (Appendix B) | `D.W0 T Ao`, `D.Wbar0 T Ao`, `D.Wiv T Ao`, `D.Wiv T Ao * S⁻¹`, `D.Psi T S` |
| `Δᵢ = diag(pⁱ₀, …, pⁱ_{T-1})` (Appendix B) | `Di i` (local), `diagonal fun t => D.p t i` |
| `𝒱(x,p)`, stability certificate | `lyapV P x p`, `IsBiquadLyapunov` |
| Assumption 3, Assumption 1.IV (Gaussian part), Assumption 4 | `PE`, `IsStdGaussianIID` (`IsStdGaussianMatrix` for matrices), hypothesis `hW : W̃W̃ᵀ ≤ γ • 1` |
| matching (19), data-based matching (20) | `Matching`, `DDMatching` |
| the block form `[𝐏, F_pX𝐐; ⋆, 𝐏]` of (39)/(41); `L₀`, `E`, `D` in the proof of Prop. 5 | `lyapBlock 𝐏 p X 𝐐`; `lyapBlock 𝐏 p X̄ⁱᵛ₁ 𝐐_x`, `Emat p`, `Dmat (S * 𝐐_x)` |
| LMIs (29), (42); `Λ(p)` | `LMI29`, `LMI42` (generic form `LMIcore`) |
| `κ_δ`, `γ_δ` of (43); `ν_δ = σ_vκ_δ/√T`; `p̄` | `kappaDelta n m s δ`, `gammaDelta n m s σ_v δ T α̂ p̄`; `nuDelta n m s σ_v δ T`; `vnorm pb` |
| IV estimates `[B̂_o Â_o] = X̄ⁱᵛ₁(Σⁱᵛ_p)⁻¹`, `Â_o`, `β_δ`, `α̂` of (44) | `ivEstimate`, `Ahat`, `betaDelta D T S σ_v δ`, `alphaHat D T S σ_v δ p̄` |

Conventions: `Aᵀ` is the transpose. `A.PosDef` is `A ≻ 0` and `(-A).PosDef` is `A ≺ 0`. `A ≤ B` is the Loewner order `(B - A).PosSemidef` (`open scoped MatrixOrder`). `ℝ^{ns}` is indexed by `s × n` and `ℝ^{m+ns}` by `m ⊕ s × n`.

The files import specific Mathlib modules rather than the whole of `Mathlib`. `import Mathlib` brings in `CStarMatrix`, whose `HMul` default instance is then picked for products of rectangular matrices and breaks rewriting with the `Matrix` lemmas.
