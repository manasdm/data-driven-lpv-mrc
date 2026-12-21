import LPVMRC.Matrix
import LPVMRC.Basic
import LPVMRC.Proposition1
import LPVMRC.Lemma1
import LPVMRC.Proposition2
import LPVMRC.Proposition3
import LPVMRC.Proposition4
import LPVMRC.Whitening
import LPVMRC.Proposition5
import LPVMRC.Proposition6
import LPVMRC.BoundAo

/-!
# Lean verification of the main results

Paper: M. Mejari, M. Banitalebi Dehkordi, D. Piga,
*Direct data-driven model-reference control for LPV systems with finite data stability
verification*, Automatica (manuscript 25-1508), revision 2. Equation and result numbers refer to
this version of the paper.

| result                               | file                        | main declaration(s)                                    |
|--------------------------------------|-----------------------------|--------------------------------------------------------|
| Proposition 1                        | `LPVMRC/Proposition1.lean`  | `proposition1`, `covariance_parameterization`          |
| Lemma 1                              | `LPVMRC/Lemma1.lean`        | `lemma1`, `lemma1_gains`, `lemma1_closedLoop`          |
| Proposition 2                        | `LPVMRC/Proposition2.lean`  | `proposition2`                                         |
| Proposition 3                        | `LPVMRC/Proposition3.lean`  | `proposition3_i`, `proposition3_ii`, `LMI28_iff_LMI29` |
| Proposition 4                        | `LPVMRC/Proposition4.lean`  | `proposition4`, `proposition4_lim`, `Wiv_tendsto_zero` |
| closed loop (38)                     | `LPVMRC/Basic.lean`         | `closedLoop_iv`                                        |
| eq. (40) (whitening), Appendix B (Ψ) | `LPVMRC/Whitening.lean`     | `Wiv_mul_eq_whitened`, `Psi_orthonormal`, `whitened_eq` |
| from (39) to (41)                    | `LPVMRC/Proposition5.lean`  | `closedLoop_whitened`                                  |
| Proposition 5, LMI (42)              | `LPVMRC/Proposition5.lean`  | `proposition5_lyap41` ((41) on `ℙ`), `proposition5_lyap39` ((39) on `ℙ`), `proposition5` (stability); uses (i)–(ii): `proposition5_certificate`, `proposition5_synthesis`; steps of the proof: `lyap_whitened`, `robust_of_LMIcore`, `LMIcore_concave` |
| Proposition 6, `γ_δ` of (43)         | `LPVMRC/Proposition6.lean`  | `proposition6`, `gammaDelta`, `kappaDelta`; bound on `‖W̃‖₂` of Appendix B: `proposition6_norm` |
| data-based bound (44)                | `LPVMRC/BoundAo.lean`       | `bound_Ao`, `bound_Ao_gauss`, `alphaHat`, `betaDelta`; `γ_δ` with the data-based `α̂`: `gamma_of_bound_Ao` |

Building this file prints the axioms used by each main theorem. The expected output is
`[propext, Classical.choice, Quot.sound]`, the standard axioms of Lean and Mathlib; in particular
no `sorryAx` (no unfinished proof) appears. The two results from the literature that are not
available in Mathlib enter as explicit hypotheses of the theorems that use them (see `README.md`):
the strong-law-of-large-numbers limits `IVLimits` (Proposition 4, Appendix A) and the
Gaussian-matrix bound `GaussMatrixBound` (Vershynin 2012, Corollary 5.35; Proposition 6 and the
bound (44)).
-/

#print axioms LPVMRC.covariance_parameterization
#print axioms LPVMRC.proposition1
#print axioms LPVMRC.lemma1
#print axioms LPVMRC.lemma1_gains
#print axioms LPVMRC.lemma1_closedLoop
#print axioms LPVMRC.proposition2
#print axioms LPVMRC.LMI28_iff_LMI29
#print axioms LPVMRC.proposition3_i
#print axioms LPVMRC.proposition3_ii
#print axioms LPVMRC.proposition4
#print axioms LPVMRC.proposition4_lim
#print axioms LPVMRC.Wiv_tendsto_zero
#print axioms LPVMRC.closedLoop_iv
#print axioms LPVMRC.Psi_orthonormal
#print axioms LPVMRC.whitened_eq
#print axioms LPVMRC.Wiv_mul_eq_whitened
#print axioms LPVMRC.exists_whitening
#print axioms LPVMRC.closedLoop_whitened
#print axioms LPVMRC.lyap25_iff_lyapBlock
#print axioms LPVMRC.lyap_whitened
#print axioms LPVMRC.Fp_mul_transpose_eq
#print axioms LPVMRC.robust_of_LMIcore
#print axioms LPVMRC.LMIcore_concave
#print axioms LPVMRC.proposition5_block
#print axioms LPVMRC.proposition5_lyap39
#print axioms LPVMRC.proposition5_lyap41
#print axioms LPVMRC.proposition5
#print axioms LPVMRC.proposition5_certificate
#print axioms LPVMRC.proposition5_synthesis
#print axioms LPVMRC.exists_isometry_factor
#print axioms LPVMRC.gammaDelta_eq
#print axioms LPVMRC.proposition6_norm
#print axioms LPVMRC.proposition6
#print axioms LPVMRC.bound_Ao
#print axioms LPVMRC.bound_Ao_gauss
#print axioms LPVMRC.gamma_of_bound_Ao
