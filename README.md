# Hall Drift Alone Cannot Expose a Neutron Star's Buried Magnetic Field: Five Exact 3D Laws

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/HVMQP.ZHLPL  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25748994  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25748993

## Abstract

Magnetic fields in the crusts of neutron stars, and in other plasmas in which only the electrons move, obey the nonlinear Hall–Ohm equation. We prove five laws for this equation in three dimensions. They need no symmetry of the field and no small amplitude, and they hold as long as a solution with the regularity stated in each theorem exists. (1) If the resistivity vanishes at the surface, Hall drift cannot change the total unsigned magnetic flux through it. A buried field stays buried, and the moment of an initially pure dipole never grows by more than a factor 3/2. (2) If the resistivity depends only on depth, the net gain of poloidal energy is at most the fraction (√(1 + Ha²) − 1)/(√(1 + Ha²) + 1) of the initial toroidal energy, where Ha is the peak Hall parameter, and the same holds in the other direction. (3) States of rigidly rotating electrons, kept up by a fixed forcing or decaying freely in a solid ball with matched coefficients, are stable against perturbations of any size at any Hall parameter. An explicit bound on the shear of the electron flow is also sufficient for stability. (4) In a closed domain, magnetic helicity limits how fast a Hall cascade can destroy magnetic energy. For uniform resistivity in a periodic box, we find the best energy floor that follows from the energy balance, the helicity balance and the spectral gap alone. (5) If the core of a star expels the field and the conductivity depends only on depth, the crust must produce a minimum Ohmic heat, fixed by the structure of the crust and by the field at the surface. In a stratified crust model in steady balance without neutrino losses, this minimum exceeds the observed thermal luminosity of all six X-ray dim isolated neutron stars with measured timing, also after corrections for stellar radius and redshift. In uniform crust models these corrections remove most of the excesses. Simulations in three dimensions are consistent with all five laws.

## Lean 4 Source (Partial)

Lean 4 source: https://github.com/david44hello/paper_hall_ohm_five_laws/tree/main/lean (checked with lake comparator and nanoda 0.4.32).

Theorem numbers as in version 1 of the paper.

This formalization is partial: ten conditional declarations (`lemma21_energy_balance_and_spectral_gap`, `theorem1a_surface_polarity_inversion_and_reg_flux`, `theorem1b_buried_barrier_and_three_halves_dipole_ceiling`, `theorem1c_finite_eta_modal_floor`, `theorem2a_bidirectional_conversion_ceiling`, `theorem2b_toroidal_breakout_selection_rules`, `theorem3_reynolds_orr_stability_and_crossover`, `theorem4b_coupled_survival_floor_optimality_and_phase_transition`, `theorem4ac_unconstrained_floor_and_open_flux`, and `theorem5_meissner_heating_floor_and_core_penetration`) formalize the analytic, algebraic, radial Sturm–Liouville, optimal-control, and spherical-Bessel core of Lemma 2.1, Theorems 1–5, and Remarks 5.1, 5.2, and 6.1 given explicit 3D PDE-to-ODE and boundary-interface hypotheses (including steps of this paper's own proof), using only Lean's three standard axioms. Complete 3D Sobolev PDE proofs and unformalized clauses (including Theorem 5(c) and time-dependent Eq. (3.5)) remain open. See [`lean/README.md`](lean/README.md) and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for the exact scope, hypotheses, and open gaps.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hall_ohm_five_laws/

## Contents

- `paper/hall_ohm_five_laws_v1.pdf`: the paper (v1, 36 pages).
- `paper/hall_ohm_five_laws_v1.tex`: its LaTeX source.
- `paper/fig1_thm1_surface_flux.pdf, paper/fig2_thm2_conversion_breakout.pdf, paper/fig3_thm3_attractor_stability.pdf, paper/fig4_thm4_pontryagin_helicity.pdf, paper/fig5_thm5_magnetar_diagnostics.pdf`: the figures.
- `lean/`: partial verified Lean 4 formalization (`lean/README.md`, `lean/WHAT_TO_READ.md`).
- `LICENSE`: licensing terms.
- `timestamps/`: independent RFC 3161 and OpenTimestamps cryptographic proofs.
- `SHA256SUMS`: checksums of the repository files.

## License

- The paper (`paper/`) and Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hall_ohm_five_laws/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hall_ohm_five_laws/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 11:15:50 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982159** (`2026-12-29 11:34:51 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hall_ohm_five_laws/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hall_ohm_five_laws/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (24 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-29 13:41:00 UTC` (verified) | Bitcoin (OpenTimestamps): submitted `2026-12-29 13:41 UTC` (pending confirmation)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
