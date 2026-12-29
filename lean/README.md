<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All ten formalized theorem blocks (covering parts of Lemma 2.1 and Theorems 1–5; omitting unformalized clauses such as Theorem 5(c) and time-dependent Eq. (3.5) listed below) are proved given explicit 3D PDE-to-ODE and boundary-interface hypotheses, including steps of this paper's own proof and regularity/domain restrictions listed below (zero custom Lean axioms).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs obey every rule of Lean's kernel | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the 10 compared theorems match their stated Lean declarations in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hall_ohm_five_laws/
<!-- LIVE-LINKS-END -->

# Hall Drift Alone Cannot Expose a Neutron Star's Buried Magnetic Field: Five Exact 3D Laws (Lean 4 Formalization)

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_hall_ohm_five_laws).

## Scope, What Is Proved, and What Remains Assumed

This folder contains the Lean 4 formalization of the analytic, algebraic, radial Sturm–Liouville, optimal-control, and spherical-Bessel core of **Lemma 2.1**, **Theorems 1–5**, and **Remarks 5.1, 5.2, and 6.1** (ten declarations in `HallOhmCrustLaw/Paper/Statements.lean`, mirrored in `RegistryChallenge.lean`, plus eight concrete compiled witnesses in `HallOhmCrustLaw/Witnesses.lean`). All Lean proofs compile without `sorry` and with zero custom Lean axioms (given the explicit PDE-interface hypotheses and regularity/domain restrictions listed below).

### Explicit Assumptions, Regularity Restrictions, and Unformalized Steps (Read First)

Because three-dimensional Sobolev Maxwell spaces, spherical-harmonic Parseval decompositions, and curved-surface divergence/Stokes theorems are not formalized here, **steps of this paper's own 3D PDE derivations sit outside Lean and appear as explicit hypotheses in the theorem statements**, alongside the exact regularity and domain restrictions listed item by item below:

1. **Lemma 2.1 (`lemma21_energy_balance_and_spectral_gap`):** For strict shells `0 < R_c < R_*` (excluding the solid-ball limit `R_c = 0`), Lean proves pointwise Hall orthogonality, the radial poloidal and toroidal Mie-mode Poincaré inequalities (`ℓ ≥ 1`) for `C²([R_c, R_*])` poloidal profiles `u` and continuous toroidal profiles `v, v'` on `[R_c, R_*]` (excluding non-`C²` / non-continuous weak profiles in `Vcal`), the spectral-gap lower bound `2 η_min / (μ₀ R_*²)`, and exponential Grönwall decay. The summed 3D Poincaré inequality `hpoinc`, the Ohmic lower bound `hQ`, the outer vacuum Robin trace `h_robin`, the global energy-decay differential inequality `hdecay`, and the compact-resolvent / discrete-eigenbasis spectral theorem for the 3D Maxwell form domain are not formalized in 3D Sobolev space and are assumed as explicit scalar hypotheses (or omitted for the spectral-theorem clause).
2. **Theorem 1(a) (`theorem1a_surface_polarity_inversion_and_reg_flux`):** Lean proves the pointwise surface polarity-inversion identity (given `J · n = 0`), the electron-drift and conormal-tangent identities, the mollifier bounds for `A_ε` and `G_ε`, and the `ε ↓ 0` limit of the regularized balance. The surface-integrated regularized balance and `O(ε)` bounds (`hbal`, `hA`, `hD`) and `J · n = 0` are assumed as explicit hypotheses, while the 3D-to-surface Faraday restriction (Eq. (3.2)) and the regular-value curve formula (Eq. (3.3)) are omitted.
3. **Theorem 1(b) (`theorem1b_buried_barrier_and_three_halves_dipole_ceiling`):** Lean proves the Grönwall zero-emergence barrier (assuming the ideal-surface `L²` differential inequality `hgron` with continuous `M`), the single-time measure-theoretic dipole ceiling `|m| ≤ (3 R_* / (2 μ₀)) ∫ |B_r|`, the exact pure-dipole ratio, and kinematic sharpness of `3/2` via a **continuous** (piecewise-linear, not `C¹`/smooth) zero-net-flux polar-cap family. Linking surface flux conservation `Φ_tot(t) = Φ_tot(0)` from part (a) to the time-dependent Eq. (3.5) and `|m(t)| ≤ (3/2)|m(0)|` is not formalized in `Statements.lean`.
4. **Theorem 1(c) (`theorem1c_finite_eta_modal_floor`):** Lean proves the finite-`η` modal departure bound (Eq. (3.7)), the pure-Ohmic limit `M_k = 0`, and the inverted space–time dissipation floor. The energy balance `E' = -Q` and the modal forcing bound `hforcing` derived by testing the 3D Hall–Ohm PDE against an eigenmode are assumed as explicit hypotheses; eigenmode `L^∞` curl regularity is not formalized.
5. **Theorem 2(a) (`theorem2a_bidirectional_conversion_ceiling`):** Lean proves `0 ≤ η_Hall(Ha_*) < 1`, `η_Hall(0) = 0`, `η_Hall(1) = 3 - 2√2`, monotonicity of `E_P + η_Hall E_T` and `E_T + η_Hall E_P`, both full bidirectional conversion ceilings (Eqs. (4.3)–(4.4)), and quadratic-form sharpness (the small-`Ha_*` asymptotic `Ha_*² / 4 + O(Ha_*⁴)` and decimal estimate `17.16%` are not in `Statements.lean`; additional helper bounds live in `Theorem2ConversionBreakout.lean`). The 3D Mie poloidal–toroidal energy budget (Eq. (4.1)) and Cauchy–Schwarz transfer bound `hTr_bound` are assumed as explicit hypotheses.
6. **Theorem 2(b) (`theorem2b_toroidal_breakout_selection_rules`):** On strict shells `0 < R_c < R_*` (excluding the solid-ball limit `R_c = 0`), Lean proves Grönwall uniqueness for symmetry-breaking perturbation energy (assuming a **continuous** Grönwall bound `M_gron` on `[t₀, T]`, excluding non-continuous `L²(t₀, T)` bounds permitted by Theorem 2(b)(i)), axial-vector reflection equivariance, and the exact necessary-and-sufficient radial breakout criteria for the twisted `ℓ = 1` and pure `Y_{2,-2}` modes. The Grönwall perturbation inequality `hbal` is assumed as an explicit hypothesis; deriving the 3D Mie Poisson-bracket PDE identities (Eqs. (4.5)–(4.6)) is not formalized, and the closed-form second-order radial formulas are defined directly in `Defs.lean`.
7. **Theorem 3 and Remarks 5.1–5.2 (`theorem3_reynolds_orr_stability_and_crossover`):** Lean proves pointwise cubic Hall cancellation, pointwise Euclidean Killing–Maxwell stress cancellation, the sufficient differential-shear exponential decay criterion (Eq. (5.5) and Remark 5.2, separating total perturbation energy `Eb` obeying `2 λ₁ Eb ≤ Qb` from crust-only perturbation energy `Eb_crust` obeying `Λ_crust Eb_crust ≤ Qb`), the inhomogeneous solid-ball resistivity bounds (Remark 5.1(2)), unforced Meissner-shell no-rigid-rotation impossibility for constant `ηc, χpos > 0` assuming `ηc J₀ = 0` on `S²_{R_c}` (Remark 5.1(3)), the exact `ℓ = 1` spherical-Bessel determinant reductions, uniqueness of the fundamental poloidal branch `k_P(a)`, and existence and uniqueness within `(0.418739973, 0.418739974)` of the `ℓ = 1` determinant coincidence root `a_*³ k_P(a_*)² = 1` (Remark 5.2; standalone-unconditional in `Theorem3ReynoldsOrr.lean`, bundled under the Reynolds–Orr hypotheses in `Statements.lean`, with `∃!` scoped to the enclosure interval). Deriving the global 3D Reynolds–Orr identity (Eq. (5.2)), its upper bound `hbal`, the spectral gaps `hgap_global`, `hgap_crust`, and `hΛ : 2 λ₁ ≤ Λ_crust`, the Remark 5.1(3) boundary condition `ηc J₀ = 0` on `S²_{R_c}`, the core-torque boundary term `I_Ω`, uniform-`η` solid-ball non-existence, `ℓ`-monotonicity of the Rayleigh quotient, identifying `k_P(a_*)` as the lowest toroidal root `k_T(a_*)`, and proving the crossover ordering `k_P ≶ k_T` on `(0, a_*)` and `(a_*, 1)` are assumed as explicit hypotheses or not formalized.
8. **Theorem 4(b) and Remark 6.1 (`theorem4b_coupled_survival_floor_optimality_and_phase_transition`):** Lean proves unconditionally (with no external PDE hypotheses in the scalar control problem) the exact Beltrami limit `χ₀ = 1`, exact global optimality and explicit attainment of `y_*(χ₀, τ)` across Regimes A and B (including existence of an optimal root `s_*` in Eq. (6.5), unique among roots attaining the floor in `Statements.lean`; standalone root uniqueness on `(0, min(τ, 1/4))` is proved in `Theorem4HelicitySurvival.lean`), Regime C infimum `0` via strictly positive trajectories, exact `χ₀ = 0` extinction, the `C¹` phase transition in `τ_kill(χ₀)` at `χ₀ = 1/2`, and the `𝕋³_L` mode-gap lower bound and late-time crossover past `τ_* = (1/2) ln(1 + 2^{-1/2})`. Two scope differences from the paper apply: (i) the formalized admissible scalar class `AdmissibleScalarTraj` consists of **piecewise-differentiable** trajectories with finite switching sets (with piecewise-smooth optimizing witnesses constructed in Regimes A and B), rather than general `AC_loc` trajectories (excluding the singular `L¹_loc` inverse-square-root attainment at `τ = τ_kill`); (ii) linking a 3D closed-domain PDE solution to `AdmissibleScalarTraj` (via the Woltjer–Arnold bound and `μ_curl = α₁²` on `𝕋³_L`) and deriving the `𝕋³_L` mode-gap inequality `G' + 2G ≥ 0` sit at the 3D PDE interface.
9. **Theorem 4(a,c) (`theorem4ac_unconstrained_floor_and_open_flux`):** Lean proves the unconstrained closed-domain survival floor (Eq. (6.2)) and the pointwise Mie-gauge open-boundary Hall relative-helicity flux integrand identity (Eq. (6.6)). The scalar differential inequalities derived from the 3D closed-domain PDE and Woltjer–Arnold inequality are assumed as explicit hypotheses; 3D integration by parts for Eq. (6.6) and the buried-field boundary vanishing are not formalized.
10. **Theorem 5 (`theorem5_meissner_heating_floor_and_core_penetration`):** For strict shells `0 < R_c < R_*` (excluding the solid-ball limit `R_c = 0` of Theorem 5(a)), continuous strictly positive radial resistivity `η ∈ C⁰([R_c, R_*])` (excluding rough or discontinuous `η ∈ L^∞(R_c, R_*)`), and `C²([R_c, R_*])` radial profiles `u, δu, udip` (excluding non-`C²` weak finite-current-energy profiles in `Vcal_pen`), Lean proves the single-multipole Green's-kernel heating floor (Eqs. (7.3) and (7.7) summand), the single-mode two-term `ℓ = 1` radial cross-term orthogonality identity underlying Eqs. (7.4) and (7.9), the exact uniform-`η` thin-crust amplification ratio and `1 / (15 ε³)` asymptotic error bound for `ε ≤ 1/2` (Eq. (7.6)), and—directly from three `ℓ = 1` radial profiles with no disconnected core-penetration hypothesis—the vector dipole floor `dipolePenMinHeating ≤ Q_dip`, the vector core-penetration bound (Eq. (7.8), without requiring `|m_surf| > 0`), and (for `|m_surf| > 0`) both halves of the aligned core-penetration lower bound (Eq. (7.10), for both `m_core / |m_surf|` and `B_{p,core}`). The 3D spherical-harmonic Mie decomposition, outer Robin trace relations, and Parseval sum `Q_ohm = Q_dip + Q_extra` (`Q_extra ≥ 0`) are assumed as explicit radial-mode hypotheses. Not formalized (or not exported to `Statements.lean`): Theorem 5(a) Euler–Lagrange necessity/uniqueness (`iff`; only sufficiency is proved in `Theorem5HeatingFloor.lean`), standalone Eq. (7.5), `H²`/`C^∞`/`L^∞` Sobolev minimizer regularity, Theorem 5(c)(i) (three-way magnetic certificate), Theorem 5(c)(ii) (thermal-balance corollary), and Theorem 5(c)(iii) (excess-dipole witness lives in `Witnesses.lean` and `Theorem5HeatingFloor.lean`, not `Statements.lean`).

### Parts of the Paper Not Formalized

- Section 8 three-dimensional GPU simulations (Tables 2–4, Figures 1–5) and real neutron-star / magnetar catalog comparisons (empirical / numerical illustrations, not mathematical theorems).
- 3D Sobolev-space compactness and elliptic regularity proofs (compact embedding `Vcal ↪ H`, Schauder regularity in Theorem 1(c), `H²`/`C^∞` regularity in Theorem 5(a)), solid-ball `R_c = 0` radial cases in Lemma 2.1, Theorem 2(b), and Theorem 5(a), rough `η ∈ L^∞` in Theorem 5, Theorem 5(a) Euler–Lagrange uniqueness (`iff`), Theorem 5(c)(i)–(iii) in `Statements.lean`, lowest-toroidal-root crossover ordering `k_P ≶ k_T` in Remark 5.2, time-dependent flux-conservation linkage to Eq. (3.5) in Theorem 1(b), and singular `L¹_loc` attainment at `τ = τ_kill` in Theorem 4(b).

## Formalized Results Summary

See [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the theorem-by-theorem mapping and [WHAT_TO_READ.md](WHAT_TO_READ.md) for the proof architecture and guide.

| Paper claim (version 1) | Lean declaration (`HallOhmCrustLaw.Paper`) | Status |
| --- | --- | --- |
| Lemma 2.1 (Eqs. 2.5–2.6; `0 < R_c`, `C²`/cont. profiles) | `lemma21_energy_balance_and_spectral_gap` | Proved given 3D PDE interface hypotheses |
| Theorem 1(a) (Eqs. 3.2–3.4) | `theorem1a_surface_polarity_inversion_and_reg_flux` | Proved given 3D surface-balance hypotheses |
| Theorem 1(b) (barrier & single-time dipole bound) | `theorem1b_buried_barrier_and_three_halves_dipole_ceiling` | Proved given `hgron` (time-dependent Eq. (3.5) via flux conservation omitted) |
| Theorem 1(c) (Eqs. 3.6–3.7) | `theorem1c_finite_eta_modal_floor` | Proved given modal forcing bound and energy balance |
| Theorem 2(a) (Eqs. 4.1–4.4) | `theorem2a_bidirectional_conversion_ceiling` | Proved given Mie energy budget and transfer bound |
| Theorem 2(b) (Eqs. 4.5–4.6; `0 < R_c`, cont. `M_gron`) | `theorem2b_toroidal_breakout_selection_rules` | Proved given second-order radial formulas and Grönwall balance |
| Theorem 3 & Remarks 5.1–5.2 (Eqs. 5.1–5.5) | `theorem3_reynolds_orr_stability_and_crossover` | Proved given Reynolds–Orr bound, spectral gaps (`hgap_global`, `hgap_crust`, `2 λ₁ ≤ Λ_crust`), and Remark 5.1(3) constant-`η, χ` `η J₀ = 0` hypothesis (`a_*` standalone-unconditional in `Theorem3ReynoldsOrr.lean`, `∃!` scoped to enclosure) |
| Theorem 4(b) & Remark 6.1 (Eqs. 6.3–6.5) | `theorem4b_coupled_survival_floor_optimality_and_phase_transition` | Proved unconditionally over piecewise-differentiable scalar trajectories (`𝕋³_L` bound given `G' + 2G ≥ 0`) |
| Theorem 4(a,c) (Eqs. 6.2, 6.6) | `theorem4ac_unconstrained_floor_and_open_flux` | Proved given closed-domain scalar inequalities (flux integrand algebraic) |
| Theorem 5 (Eqs. 7.3–7.4, 7.6–7.10; `0 < R_c`, `C⁰` `η`, `C²` profiles) | `theorem5_meissner_heating_floor_and_core_penetration` | Proved given radial Mie mode decomposition and `Q_extra ≥ 0` |

## How to Verify

### Prerequisites

- [elan](https://github.com/leanprover/elan) (which reads `lean-toolchain` and installs Lean `v4.37.1`)
- Sufficient RAM (about 4 GiB peak RSS for building and checking this library)

### Build, Axiom Print, and Comparator Verification

From this `lean/` directory, run:

```bash
lake build HallOhmCrustLaw RegistryChallenge RegistrySolution && \
lake env lean PrintAxioms.lean && \
lake --no-cache comparator --config=comparator.json
```

Expected output:

- `lake build` succeeds with exit code `0`.
- `PrintAxioms.lean` checks all ten main declarations and eight concrete witnesses, reporting only Lean's three standard axioms and no `sorry` or custom axioms.
- `lake comparator` compares the proved statements in `RegistrySolution` against the statement-only challenge in `RegistryChallenge` (referencing `HallOhmCrustLaw.Defs`) and prints `Your solution is okay!` with exit code `0`.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE).
