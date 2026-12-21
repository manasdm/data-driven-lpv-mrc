# Direct data-driven model-reference control for LPV systems

Code and machine-checked proofs for the paper

> M. Mejari, M. Banitalebi Dehkordi, D. Piga,
> *Direct data-driven model-reference control for LPV systems with finite data stability verification*,
> submitted to Automatica (manuscript 25-1508).

<p align="center">
  <img src="figures/MuJoCo_closed_loop_runtime.gif" width="100%" alt="Unbalanced disk in MuJoCo, controlled by the LPV controller designed from data">
</p>
<p align="center"><em>An unbalanced disk simulated in the MuJoCo physics engine, controlled by an LPV controller designed from noisy data only (no model). Right, from top: angle and reference, angular velocity, deviation from the desired (reference-model) response, motor voltage.</em></p>

## What problem is solved?

Many systems behave differently depending on an operating condition that can be measured. For the disk above, gravity pulls harder or softer depending on the angle. Such systems are *linear parameter-varying* (LPV): their dynamics depend on a measured *scheduling signal* $p_t$.

We want a controller

$$u_t = \mathcal{K}_x(p_t)\,x_t + \mathcal{K}_r(p_t)\,r_t$$

that makes the closed loop behave like a **reference model** chosen by the user (for example: "reach the reference smoothly, without overshoot"), and that is **guaranteed to be stable**. The catch: **the system model is unknown**. We only have a finite number of measured inputs, states and scheduling signals, and the measured states are **noisy**.

## How? The method in four steps

1. **Collect data.** Run the system twice with the same input. The second run provides *instrumental variables*: since its noise is independent of the first run's noise, it removes the bias that measurement noise would otherwise cause.
2. **Solve one convex problem.** The controller is written directly in terms of a few averaged data matrices, so the design is a semidefinite program (SDP) whose size does not grow with the amount of data. It minimizes the mismatch with the reference model, and stability is imposed through a Lyapunov function that also depends on the scheduling signal.
3. **Read off the controller.** The controller gains follow in closed form from the solution of the SDP. No model is identified at any point.
4. **Check stability with finite data.** With finitely many noisy samples a small noise term remains. Its size is bounded from the data with a prescribed probability (the bound shrinks as 1/T). A single linear matrix inequality then either *certifies* that the designed controller is stabilizing, or is imposed *during* the design to make the controller robustly stabilizing by construction.

The paper proves that this works: the design is consistent as the amount of data grows (the noise effect vanishes), and the finite-data certificate holds with probability at least $1-\delta$.

## Repository contents

| File / folder | What it is |
|---|---|
| `LPV_MRC_paper_results.ipynb` | Reproduces all numbers, figures and the table of Section 6 of the paper (academic example and unbalanced disk), except the MuJoCo results |
| `LPV_MRC_unbalanced_disk_MuJoCo.ipynb` | The unbalanced disk as a MuJoCo physics model: the design of Section 6.2 repeated on MuJoCo data, Fig. 3 of the paper, and the animations |
| `unbalanced_disk.xml` | MuJoCo model of the unbalanced disk (written by the MuJoCo notebook) |
| `figures/` | Figures produced by the notebooks: `Fig1_MC_Lyapunov.pdf`, `Fig2_MC_states.pdf`, `Fig3_disk_states.pdf` (Figs. 1–3 of the paper), the GIFs and further MuJoCo figures |
| `results/` | All numbers reported in the paper, written by the notebooks (`summary.json`, `summary_mujoco.json`) |
| `lean/` | Lean 4 proofs of the theoretical results (Propositions 1–6, Lemma 1 and the bound (44)); see [`lean/README.md`](lean/README.md) |
| `requirements.txt` | Python dependencies |

## Reproduce the results of the paper (Python)

Requires Python ≥ 3.10.

```bash
pip install -r requirements.txt
jupyter nbconvert --to notebook --execute --inplace LPV_MRC_paper_results.ipynb
jupyter nbconvert --to notebook --execute --inplace LPV_MRC_unbalanced_disk_MuJoCo.ipynb
```

(or open the notebooks with `jupyter notebook` and run all cells). Each notebook takes about one minute with MOSEK. The last cell of `LPV_MRC_paper_results.ipynb` compares every number with the value printed in the paper.

**Solvers.** The SDPs are solved with [CVXPY](https://www.cvxpy.org). If [MOSEK](https://www.mosek.com) is installed and licensed (free academic licences), it is used; otherwise the open-source solver CLARABEL is used, with SCS as a fallback. The numbers in the paper were obtained with MOSEK. The design results (Table 1, Figs. 1–3) are the same with CLARABEL to 3–4 digits. The finite-data certificate LMIs are numerically delicate: with CLARABEL/SCS they may end with "no certificate (numerical failure)", so MOSEK is needed to reproduce those results.

**MuJoCo.** `pip install mujoco` (tested with MuJoCo 4.0.1). Offscreen rendering (the animations) needs OpenGL; on a headless Linux machine set `MUJOCO_GL=egl` (or `osmesa`). The model can be explored interactively with `python -m mujoco.viewer --mjcf=unbalanced_disk.xml`.

**Your own data.** With the routines of the paper notebook (Section 1), provide the input `u` (m × T), the noisy states of two experiments with the same input and initial state, `x` and `x_iv` (each n × (T+1)), the scheduling signal `p` (s × T), the vertices of the scheduling set `p_vert` (s × n_v) and the reference model `A_M`, `B_M` (lists of s matrices of size n × n):

```python
dm  = data_matrices(u, x, x_iv, p)
sol = lpv_mrc_sdp(dm, A_M, B_M, p_vert)   # gains: sol["Kx"][i], sol["Kr"][i], i = 1..s
```

The gains are applied as $\mathcal{K}_x(p)=\sum_i p^i K^i_x$ and $\mathcal{K}_r(p)=\sum_i p^i K^i_r$.

## Machine-checked proofs (Lean)

[Lean](https://lean-lang.org) is a programming language in which mathematical proofs can be written and **checked by the computer**: if the project compiles, every proof in it is correct (relative to the stated assumptions). The folder `lean/` contains the proofs of the theoretical results of the paper, using the [Mathlib](https://github.com/leanprover-community/mathlib4) library.

**Basic use.**

1. Install [elan](https://github.com/leanprover/elan), the Lean installer (instructions: <https://lean-lang.org/install/>). It picks the right Lean version automatically.
2. Check all proofs:

   ```bash
   cd lean
   lake exe cache get   # download the precompiled Mathlib (several GB, once)
   lake build           # check all proofs (a few minutes)
   ```

3. The build ends without errors and prints, for each main theorem, a line such as

   ```
   'LPVMRC.proposition5' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```

   These are the three standard axioms of Lean: no proof is left unfinished (an unfinished proof would show `sorryAx`). Two results from the literature that are not in Mathlib (a strong law of large numbers and a bound on Gaussian random matrices) enter as explicit hypotheses of the theorems that use them.

4. To read a result, open `lean/` in VS Code with the *Lean 4* extension. Each result has its own file, e.g. Proposition 5 is `theorem proposition5` in `lean/LPVMRC/Proposition5.lean`, preceded by a comment that states it as in the paper.

| Paper | Lean file (`lean/LPVMRC/…`) | Main theorem(s) |
|---|---|---|
| Proposition 1 | `Proposition1.lean` | `proposition1`, `covariance_parameterization` |
| Lemma 1 | `Lemma1.lean` | `lemma1` |
| Proposition 2 | `Proposition2.lean` | `proposition2` |
| Proposition 3 | `Proposition3.lean` | `proposition3_i`, `proposition3_ii` |
| Proposition 4 | `Proposition4.lean` | `proposition4` |
| Proposition 5, LMI (42) | `Proposition5.lean` | `proposition5`, `proposition5_lyap41`, `proposition5_certificate`, `proposition5_synthesis` |
| Proposition 6, bound $\gamma_\delta$ (43) | `Proposition6.lean` | `proposition6` |
| Data-based bound (44) | `BoundAo.lean` | `bound_Ao_gauss`, `gamma_of_bound_Ao` |

The full correspondence, the two assumed results and the formalization choices are described in [`lean/README.md`](lean/README.md).

## Citation

```bibtex
@article{mejari_lpv_mrc,
  author  = {Mejari, M. and Banitalebi Dehkordi, M. and Piga, D.},
  title   = {Direct data-driven model-reference control for {LPV} systems with finite data stability verification},
  journal = {Automatica},
  note    = {Under review}
}
```

## Contact

Manas Mejari, IDSIA Dalle Molle Institute for Artificial Intelligence, SUPSI, Lugano, Switzerland (manas.mejari@supsi.ch).
