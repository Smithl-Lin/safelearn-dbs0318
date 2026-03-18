# SafeLearn-DBS

**Machine-auditable safety guarantees for adaptive deep brain stimulation**

A Lean 4 formalization implementing a multi-level control barrier function (CBF) safety framework for adaptive deep brain stimulation (DBS), from foundational mathematics through an eighteen-level compositional safety certificate.

## Key Statistics

| Metric | Value |
|--------|-------|
| Lean 4 files | 159 |
| Lines of proof code | 49,360 |
| Unresolved `sorry` | 1 (`kl_as_bregman` in L16 -- structurally unprovable in Lean's `log` convention) |
| Proof levels | 39 hierarchical levels (L1--L39) |
| Safety chain depth | 19-level compositional certificate |
| Core theorems proved from zero | 120+ |

## Repository Structure

```
safelearn-dbs/
  src/
    lean4/
      AIMath.lean             # Root import manifest
      lakefile.toml           # Lake build configuration
      lean-toolchain          # Lean 4 toolchain version
      AIMath/
        L1/                   # Bezout, Lagrange, Peano arithmetic
        L2/                   # Brouwer FPT, quadratic reciprocity
        L3/                   # FTA, Sylow theorem
        L4/                   # Galois theory, Lebesgue measure
        L5/                   # Spectral theorem, operator theory
        L6/                   # Probability foundations
        L7/                   # Brownian motion, martingales
        L8/                   # Ito calculus, continuous safety
        L9/                   # Fourier analysis, ergodic theory
        L10/                  # Verified computation, spectral gap
        L11/                  # Wavelets, semigroups, entropy
        L12/                  # Nonstationary SDE, BCI safety
        L13/                  # Modular forms, Ramanujan bounds
        L14/                  # Bayesian inference, PAC-Bayes
        L15/                  # Optimal transport, Wasserstein safety
        L16/                  # Online convex optimization, bandits
        L17/                  # Robust DRO, transfer learning
        L18/                  # Nonstationary robustness, temporal composition
        L19/                  # Information theory, channel capacity
        L20/                  # Spatial safety, drift detection
        L21/                  # Safety restoration, CBF-QP
        L22/                  # Joint state space, decoder stability
        L23/                  # Stochastic approximation, 7-level cert
        L24/                  # Concentration inequalities, Pareto safety
        L25/                  # Martingale convergence, measure change
        L26/                  # Ergodic safety bounds
        L27/                  # Hecke operators, Ramanujan-Petersson
        L28/                  # Causal inference, counterfactual safety
        L29/                  # Runtime verification, WCET
        L30/                  # Neural coding, stimulation interference
        L31/                  # Biophysical safety (thermal, electrochemical)
        L32/                  # Closed-loop learning safety (PAC)
        L33/                  # Differential privacy safety
        L34/                  # Adversarial robustness safety
        L35/                  # Multimodal fusion safety
        L36/                  # Long-range dependency safety
        L37/                  # Population-level safety
        L38/                  # Multi-scale safety
        L39/                  # Information geometry safety
        Pinsker.lean          # Pinsker inequality
        Ville.lean            # Ville inequality
    utils/                    # Python utilities
      auto_prover/            # MCTS-based auto-prover
      mcp_registry/           # Lean 4 dependency checks
  tests/                      # Python test suite
  docs/                       # Documentation
    proof_standards.md        # Cumulative proof review standards (R0.1--R18.7)
    training_roadmap.md       # Training and development roadmap
    publication_strategy.md   # Publication strategy
    toolchain_architecture.md # Lean 4 toolchain architecture
    ...
```

## The Safety Chain

The core contribution is a compositional safety certificate where each level adds a provably bounded safety factor:

```
Total safety budget = epsilon * gamma * kappa * rho * sigma * tau * upsilon
                    * zeta * eta * theta * lambda * mu * nu * xi * omicron
                    * pi * phi * psi * omega
```

Each factor is proved to lie in `(0, 1]`, guaranteeing that the total safety budget remains strictly positive. The chain extends from foundational control barrier functions (L8) through nineteen levels of composition addressing:

- **Stochastic safety** (Ito calculus, SDEs)
- **Bayesian uncertainty** (PAC-Bayes, posterior concentration)
- **Distributional robustness** (Wasserstein DRO, ambiguity sets)
- **Online adaptation** (regret bounds, bandit safety)
- **Causal reasoning** (do-calculus, counterfactual bounds)
- **Physical constraints** (thermal diffusion, electrochemistry)
- **Privacy** (differential privacy composition)
- **Adversarial robustness** (perturbation certificates)
- **Population heterogeneity** (multi-patient safety)

## Building

Requires Lean 4 and Mathlib:

```bash
# Install elan (Lean version manager)
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh

# Build
cd src/lean4
lake build
```

## The Single Sorry

`L16/OnlineConvexOpt.lean` contains one `sorry` in `kl_as_bregman`. This is structurally unprovable because `x * log(x)` is not `ConvexOn Set.univ` under Lean/Mathlib's convention where `Real.log x = 0` for `x <= 0`. The KL divergence is used downstream via an alternative path that does not depend on this lemma.

## Mathlib Contributions

Two results from this project were contributed to Mathlib:
- PR [#36637](https://github.com/leanprover-community/mathlib4/pull/36637)
- PR [#36641](https://github.com/leanprover-community/mathlib4/pull/36641)

## Citation

If you use this work, please cite:

```bibtex
@software{lin2026safelearn,
  author       = {Lin, Wei and Lau, Tsz Yeung},
  title        = {{SafeLearn-DBS}: Machine-auditable safety guarantees
                  for adaptive deep brain stimulation},
  year         = 2026,
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.XXXXXXX},
  url          = {https://github.com/Smith1-Lin/safelearn-dbs}
}
```

## License

MIT License. See [LICENSE](LICENSE).

## Authors

- **Wei Lin, MD, PhD** -- Mayo Clinic, Jacksonville, FL
- **Tsz Yeung Lau** -- Weill Cornell Medicine / Houston Methodist
