-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HallOhmCrustLaw.Defs

@[expose] public section

/-!
# Comparator Challenge Statements (`RegistryChallenge`)

Exact statement-only mirror of `HallOhmCrustLaw.Paper.Statements` for independent verification
with `lake comparator`, referencing shared definitions in `HallOhmCrustLaw.Defs`.
-/

noncomputable section

namespace HallOhmCrustLaw.Paper

open MeasureTheory Set Filter Topology
open HallOhmCrustLaw

/-- **Lemma 2.1** (Exact Energy Balance, Mie-Mode Poincaré Inequality, Spectral Gap, and
Exponential Energy Decay, Eqs. 2.5--2.6).
Assumes `ℓ ≥ 1`, `0 < Rc < Rstar`, `ηmin > 0`, `μ₀ > 0`, `E_val > 0`, `T ≥ 0`; `C²` radial
poloidal profile `u` on `[Rc, Rstar]` with `u(Rc) = 0` and vacuum Robin condition
`u'(Rstar) + (ℓ / Rstar) u(Rstar) = 0`; continuous toroidal profile `v, v'` on `[Rc, Rstar]`;
3D summed Poincaré bound `hpoinc`, Ohmic lower bound `hQ`, and differential energy-decay
inequality `hdecay` (`E' ≤ -2 λ₁ E`) for continuous `E` differentiable on `(0, T)`. -/
theorem lemma21_energy_balance_and_spectral_gap
    (χ : ℝ) (J B : Vec3)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {Rc Rstar ηmin μ₀ E_val Q_val curlSq T lam1 : ℝ}
    (hRc : 0 < Rc) (hRcR : Rc < Rstar)
    (hη : 0 < ηmin) (hμ : 0 < μ₀) (hE : 0 < E_val) (hT : 0 ≤ T)
    {u u' u'' v v' E E' : ℝ → ℝ}
    (hu : ∀ r ∈ Icc Rc Rstar, HasDerivAt u (u' r) r)
    (hu' : ∀ r ∈ Icc Rc Rstar, HasDerivAt u' (u'' r) r)
    (hu'_cont : ContinuousOn u' (Icc Rc Rstar))
    (hu''_cont : ContinuousOn u'' (Icc Rc Rstar))
    (h_in : u Rc = 0)
    (h_robin : u' Rstar + ((ℓ : ℝ) / Rstar) * u Rstar = 0)
    (hv_cont : ContinuousOn v (Icc Rc Rstar))
    (hv'_cont : ContinuousOn v' (Icc Rc Rstar))
    (hpoinc : 2 * μ₀ * E_val ≤ (Rstar ^ 2 / 2) * curlSq)
    (hQ : (ηmin / μ₀ ^ 2) * curlSq ≤ Q_val)
    (hE_cont : ContinuousOn E (Icc 0 T))
    (hE_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt E (E' t) t)
    (hdecay : ∀ t ∈ Ioo 0 T, E' t ≤ -2 * lam1 * E t) :
    dotProduct (hallElectric χ J B) J = 0 ∧
    poloidalModeEnergy ℓ Rc Rstar u u' ≤
      (Rstar ^ 2 / ((ℓ : ℝ) * ((ℓ : ℝ) + 1))) * poloidalModeCurlSq ℓ Rc Rstar u u'' ∧
    toroidalModeEnergy ℓ Rc Rstar v ≤
      (Rstar ^ 2 / ((ℓ : ℝ) * ((ℓ : ℝ) + 1))) * toroidalModeCurlSq ℓ Rc Rstar v v' ∧
    0 < spectralGapLower ηmin μ₀ Rstar ∧
    spectralGapLower ηmin μ₀ Rstar ≤ Q_val / (2 * E_val) ∧
    (∀ t ∈ Icc 0 T, E t ≤ E 0 * Real.exp (-2 * lam1 * t)) := by
  sorry

/-- **Theorem 1(a)** (Surface Polarity-Inversion Identity and Regularized `L¹` Flux Law,
Eqs. 3.2--3.4).
Assumes unit normal `n`, zero normal current `J · n = 0`; odd, continuous, monotone `C¹`
mollifier `σ₁` with `σ₁(z) = 1` for `z ≥ 1`, continuous even nonnegative `σ₁'` supported in
`[-1, 1]`; and regularized surface-integrated balance `hbal` (`A_diff ε = drift ε + ohmic ε`)
with `O(ε)` bounds `hA` and `hD` for all `ε > 0`. -/
theorem theorem1a_surface_polarity_inversion_and_reg_flux
    (χ η : ℝ) (n ν J Jpar B : Vec3) (hn : IsUnitVec n) (hJn : dotProduct J n = 0)
    {σ₁ σ₁' : ℝ → ℝ}
    (hσ_deriv : ∀ z, HasDerivAt σ₁ (σ₁' z) z)
    (hσ_cont : Continuous σ₁)
    (hσ'_cont : Continuous σ₁')
    (hσ_odd : ∀ z, σ₁ (-z) = -σ₁ z)
    (hσ_mono : Monotone σ₁)
    (hσ_one : ∀ z, 1 ≤ z → σ₁ z = 1)
    (hσ'_nonneg : ∀ z, 0 ≤ σ₁' z)
    (hσ'_even : ∀ z, σ₁' (-z) = σ₁' z)
    (hσ'_zero : ∀ z, 1 ≤ |z| → σ₁' z = 0)
    {Phi0 PhiT C₁ C₂ : ℝ} {A_diff drift ohmic : ℝ → ℝ}
    (hbal : ∀ ε > 0, A_diff ε = drift ε + ohmic ε)
    (hA : ∀ ε > 0, |A_diff ε - (PhiT - Phi0)| ≤ C₁ * ε)
    (hD : ∀ ε > 0, |drift ε| ≤ C₂ * ε) :
    tangProj n (hallElectric χ J B) = (χ * dotProduct B n) • crossProduct (tangProj n J) n ∧
    (dotProduct B n = 0 → tangProj n (hallElectric χ J B) = 0) ∧
    crossProduct (tangProj n (hallElectric χ J B)) n =
      (dotProduct B n) • electronVel χ (tangProj n J) ∧
    dotProduct (η • crossProduct Jpar n) ν = η * dotProduct Jpar (crossProduct n ν) ∧
    (∀ ε > 0, ∀ s, |regAbs σ₁ ε s - (|s|)| ≤ ε) ∧
    (∀ ε > 0, ∀ s, |regDriftAux σ₁' ε s| ≤ ε * (∫ z in (0 : ℝ)..1, z * σ₁' z)) ∧
    Tendsto ohmic (𝓝[>] 0) (𝓝 (PhiT - Phi0)) ∧
    ((∀ ε > 0, ohmic ε = 0) → PhiT = Phi0) := by
  sorry

/-- **Theorem 1(b)** (Ideal-Hall Zero-Emergence Barrier and Kinematically Sharp `3/2` Dipole
Ceiling, Eq. 3.5).
Assumes `T ≥ 0`, `μ₀ > 0`, `Rstar > 0`, `B0 > 0`, `ε > 0`; continuous nonnegative `I₂` on
`[0, T]` with `I₂(0) = 0`, differentiable on `(0, T)` with `I₂' ≤ M I₂` for continuous `M`;
and an integrable surface normal field `Br` with unit normal map `rhat` and integrable components
`Br * rhat_i` on `(X, μ)`. -/
theorem theorem1b_buried_barrier_and_three_halves_dipole_ceiling
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T μ₀ Rstar B0 ε : ℝ} (hT : 0 ≤ T) (hμ : 0 < μ₀) (hR : 0 < Rstar) (hB0 : 0 < B0) (hε : 0 < ε)
    {I₂ I₂' M : ℝ → ℝ}
    (hI_cont : ContinuousOn I₂ (Icc 0 T))
    (hI_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ I₂ t)
    (hI_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt I₂ (I₂' t) t)
    (hM_cont : ContinuousOn M (Icc 0 T))
    (hgron : ∀ t ∈ Ioo 0 T, I₂' t ≤ M t * I₂ t)
    (h0 : I₂ 0 = 0)
    {Br : X → ℝ} {rhat : X → Vec3}
    (hBr_int : Integrable Br μ)
    (hunit : ∀ x, IsUnitVec (rhat x))
    (hcomp_int : ∀ i : Fin 3, Integrable (fun x => Br x * rhat x i) μ) :
    (∀ t ∈ Icc 0 T, I₂ t = 0) ∧
    vnorm ((3 * Rstar / (2 * μ₀)) • (fun i : Fin 3 => ∫ x, Br x * rhat x i ∂μ)) ≤
      (3 * Rstar / (2 * μ₀)) * (∫ x, |Br x| ∂μ) ∧
    axisymDipoleZ μ₀ Rstar (fun θ => B0 * Real.cos θ) =
      (Rstar / μ₀) * axisymUnsignedFlux Rstar (fun θ => B0 * Real.cos θ) ∧
    (∃ Br_cap : ℝ → ℝ,
      Continuous Br_cap ∧
      axisymNetFlux Rstar Br_cap = 0 ∧
      0 < axisymUnsignedFlux Rstar Br_cap ∧
      (1 - ε) * ((3 * Rstar / (2 * μ₀)) * axisymUnsignedFlux Rstar Br_cap) ≤
        axisymDipoleZ μ₀ Rstar Br_cap) := by
  sorry

/-- **Theorem 1(c)** (Finite-`η` Space--Time Ohmic Mode-Growth Floor, Eqs. 3.6--3.7).
Assumes `T ≥ 0`, `lamK > 0`, `Mk ≥ 0`; `C¹` modal amplitude `ak` and `C¹` nonnegative energy `E`
with `E' = -Q` for continuous nonnegative `Q` on `[0, T]`, obeying the modal forcing bound
`|ak' + lamK * ak| ≤ Mk * √(Q * E)` on `[0, T]`. -/
theorem theorem1c_finite_eta_modal_floor
    {T lamK Mk : ℝ} {ak ak' E Q : ℝ → ℝ}
    (hT : 0 ≤ T) (hlam : 0 < lamK) (hMk : 0 ≤ Mk)
    (ha_cont : ContinuousOn ak (Icc 0 T))
    (ha_deriv : ∀ t ∈ Icc 0 T, HasDerivAt ak (ak' t) t)
    (ha'_cont : ContinuousOn ak' (Icc 0 T))
    (hE_cont : ContinuousOn E (Icc 0 T))
    (hE_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ E t)
    (hE_deriv : ∀ t ∈ Icc 0 T, HasDerivAt E (-Q t) t)
    (hQ_cont : ContinuousOn Q (Icc 0 T))
    (hQ_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ Q t)
    (hforcing : ∀ t ∈ Icc 0 T, |ak' t + lamK * ak t| ≤ Mk * Real.sqrt (Q t * E t)) :
    |ak T - Real.exp (-lamK * T) * ak 0| ≤ modalGrowthRHS Mk lamK T (E 0) (E T) ∧
    (Mk = 0 → ak T = Real.exp (-lamK * T) * ak 0) ∧
    (0 < Mk → 0 < T →
      4 * lamK * (ak T - Real.exp (-lamK * T) * ak 0) ^ 2 /
        (Mk ^ 2 * (1 - Real.exp (-2 * lamK * T))) ≤ E 0 ^ 2 - E T ^ 2) := by
  sorry

/-- **Theorem 2(a)** (Algebraic Bidirectional Poloidal--Toroidal Conversion Ceiling
`η_Hall(Ha_*)`, Eqs. 4.1--4.4, and Quadratic-Form Sharpness).
Assumes `T ≥ 0`, `Ha ≥ 0`; continuous nonnegative `Ep, Et` on `[0, T]` differentiable on
`(0, T)` with nonnegative `Qp, Qt` satisfying `Ep' = -Qp + Tr`, `Et' = -Qt - Tr`, and
`|Tr| ≤ Ha * √(Qp * Qt)` on `(0, T)`. -/
theorem theorem2a_bidirectional_conversion_ceiling
    {T Ha : ℝ} {Ep Ep' Et Et' Qp Qt Tr : ℝ → ℝ}
    (hT : 0 ≤ T) (hHa : 0 ≤ Ha)
    (hEp_cont : ContinuousOn Ep (Icc 0 T))
    (hEt_cont : ContinuousOn Et (Icc 0 T))
    (hEp_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ Ep t)
    (hEt_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ Et t)
    (hEp_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt Ep (Ep' t) t)
    (hEt_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt Et (Et' t) t)
    (hQp_nonneg : ∀ t ∈ Ioo 0 T, 0 ≤ Qp t)
    (hQt_nonneg : ∀ t ∈ Ioo 0 T, 0 ≤ Qt t)
    (hEp_eq : ∀ t ∈ Ioo 0 T, Ep' t = -Qp t + Tr t)
    (hEt_eq : ∀ t ∈ Ioo 0 T, Et' t = -Qt t - Tr t)
    (hTr_bound : ∀ t ∈ Ioo 0 T, |Tr t| ≤ Ha * Real.sqrt (Qp t * Qt t)) :
    0 ≤ etaHall Ha ∧
    etaHall Ha < 1 ∧
    etaHall 0 = 0 ∧
    etaHall 1 = 3 - 2 * Real.sqrt 2 ∧
    AntitoneOn (fun t => Ep t + etaHall Ha * Et t) (Icc 0 T) ∧
    AntitoneOn (fun t => Et t + etaHall Ha * Ep t) (Icc 0 T) ∧
    Ep T - Ep 0 ≤ etaHall Ha * (Et 0 - Et T) ∧
    Ep T - Ep 0 ≤ etaHall Ha * Et 0 ∧
    Et T - Et 0 ≤ etaHall Ha * (Ep 0 - Ep T) ∧
    Et T - Et 0 ≤ etaHall Ha * Ep 0 ∧
    (∀ qt : ℝ, 0 < qt →
      let lam := etaHall Ha;
      let qp := lam * qt;
      let tr := Ha * Real.sqrt (qp * qt);
      -qp + tr = lam * (qt + tr)) := by
  sorry

/-- **Theorem 2(b)** (3D Toroidal-Breakout Selection Rules, Axial-Vector Reflection
Equivariance, and Second-Order Interior Breakout Criteria, Eqs. 4.5--4.6).
Assumes `t0 ≤ T`, `μ₀ > 0`, `0 < Rc < Rstar`; continuous nonnegative `Eb` on `[t0, T]` with
`Eb(t0) = 0`, differentiable on `(t0, T)` with `Eb' ≤ -Qb + M_gron √(Qb Eb)` for nonnegative
`Qb` and continuous `M_gron`; an improper orthogonal reflection matrix `Mrefl`
(`Mreflᵀ Mrefl = 1`, `det Mrefl = -1`); continuous nonnegative `χ` and continuous `f` on
`[Rc, Rstar]`, differentiable on `(Rc, Rstar)` with outer vacuum condition `f(Rstar) = 0`. -/
theorem theorem2b_toroidal_breakout_selection_rules
    {t0 T μ₀ Rc Rstar : ℝ} (htT : t0 ≤ T) (hμ : 0 < μ₀) (hRc : 0 < Rc) (hRcR : Rc < Rstar)
    {Eb Eb' Qb M_gron : ℝ → ℝ}
    (hEb_cont : ContinuousOn Eb (Icc t0 T))
    (hEb_nonneg : ∀ t ∈ Icc t0 T, 0 ≤ Eb t)
    (hEb_deriv : ∀ t ∈ Ioo t0 T, HasDerivAt Eb (Eb' t) t)
    (hQb_nonneg : ∀ t ∈ Ioo t0 T, 0 ≤ Qb t)
    (hM_cont : ContinuousOn M_gron (Icc t0 T))
    (hbal : ∀ t ∈ Ioo t0 T, Eb' t ≤ -Qb t + M_gron t * Real.sqrt (Qb t * Eb t))
    (h0 : Eb t0 = 0)
    (Mrefl : Matrix (Fin 3) (Fin 3) ℝ) (horth : Mrefl.transpose * Mrefl = 1) (hdet : Mrefl.det = -1)
    (u v : Vec3)
    {χ χ' f₁ f₂ f₁' f₂' f f' : ℝ → ℝ}
    (hχ_cont : ContinuousOn χ (Icc Rc Rstar))
    (hf_cont : ContinuousOn f (Icc Rc Rstar))
    (hχ_nonneg : ∀ r ∈ Icc Rc Rstar, 0 ≤ χ r)
    (hχ_deriv : ∀ r ∈ Ioo Rc Rstar, HasDerivAt χ (χ' r) r)
    (hf_deriv : ∀ r ∈ Ioo Rc Rstar, HasDerivAt f (f' r) r)
    (hf_outer : f Rstar = 0) :
    (∀ t ∈ Icc t0 T, Eb t = 0) ∧
    Mrefl.mulVec (crossProduct u v) = -crossProduct (Mrefl.mulVec u) (Mrefl.mulVec v) ∧
    ((∀ r ∈ Ioo Rc Rstar, ∀ nx ny nz : ℝ, nx ^ 2 + ny ^ 2 + nz ^ 2 = 1 →
        twistedL1SecondOrder μ₀ r (χ r) (f₁ r) (f₂ r) (f₁' r) (f₂' r) nx ny nz = 0) ↔
      (∀ r ∈ Ioo Rc Rstar, χ r * (f₂ r * f₁' r - f₁ r * f₂' r) = 0)) ∧
    ((∀ r ∈ Ioo Rc Rstar, ∀ nx ny nz : ℝ, nx ^ 2 + ny ^ 2 + nz ^ 2 = 1 →
        pureY2m2SecondOrder μ₀ r (χ r) (χ' r) (f r) (f' r) nx ny nz = 0) ↔
      (∀ r ∈ Ioo Rc Rstar, χ r * f r = 0)) := by
  sorry

/-- **Theorem 3** (Resistive Reynolds--Orr Algebraic Cancellations, Rigid-Rotation Regimes,
Sufficient Differential-Shear Criterion, and Spherical-Bessel Determinant Origin and Uniqueness
of the `ℓ = 1` Coincidence Root `a_* ∈ (0.418739973, 0.418739974)`, Eqs. 5.1--5.5 and
Remarks 5.1--5.2).
Assumes `T ≥ 0`, `μ₀ > 0`, `lam1 > 0`, `2 lam1 ≤ Λcrust`, `Sbar ≥ 0`, `ηc > 0`, `Rc > 0`,
`Rstar > 0`; continuous nonnegative total perturbation energy `Eb` on `[0, T]` differentiable on
`(0, T)`, nonnegative crust-only perturbation energy `Eb_crust`, nonnegative `Qb`, `0 ≤ S ≤ Sbar`,
global spectral gap `2 lam1 * Eb ≤ Qb`, crust-weighted Rayleigh bound `Λcrust * Eb_crust ≤ Qb`,
and Reynolds--Orr inequality `Eb' ≤ -Qb + S * √(Qb * 2 μ₀ Eb_crust)` on `(0, T)`. -/
theorem theorem3_reynolds_orr_stability_and_crossover
    (χ μ₀ : ℝ) (B0 J0 b j Ωe r : Vec3)
    {T lam1 Λcrust Sbar ηc Rc Rstar : ℝ} {Eb Eb' Eb_crust Qb S : ℝ → ℝ}
    (hT : 0 ≤ T) (hμ : 0 < μ₀) (hlam : 0 < lam1) (hΛ : 2 * lam1 ≤ Λcrust) (hSbar : 0 ≤ Sbar)
    (hηc : 0 < ηc) (hRc : 0 < Rc) (hRstar : 0 < Rstar)
    (hEb_cont : ContinuousOn Eb (Icc 0 T))
    (hEb_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ Eb t)
    (hEb_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt Eb (Eb' t) t)
    (hEb_crust_nonneg : ∀ t ∈ Ioo 0 T, 0 ≤ Eb_crust t)
    (hQb_nonneg : ∀ t ∈ Ioo 0 T, 0 ≤ Qb t)
    (hS_nonneg : ∀ t ∈ Ioo 0 T, 0 ≤ S t)
    (hS_le : ∀ t ∈ Ioo 0 T, S t ≤ Sbar)
    (hgap_global : ∀ t ∈ Ioo 0 T, 2 * lam1 * Eb t ≤ Qb t)
    (hgap_crust : ∀ t ∈ Ioo 0 T, Λcrust * Eb_crust t ≤ Qb t)
    (hbal : ∀ t ∈ Ioo 0 T, Eb' t ≤ -Qb t + S t * Real.sqrt (Qb t * (2 * μ₀ * Eb_crust t))) :
    dotProduct j (crossProduct j b) = 0 ∧
    (∑ i : Fin 3, ∑ k : Fin 3, rigidVelJac Ωe i k * maxwellStress μ₀ b i k) = 0 ∧
    dotProduct (rigidVel Ωe r) r = 0 ∧
    (Sbar ≤ Real.sqrt (Λcrust / (2 * μ₀)) →
      ∀ t ∈ Icc 0 T,
        Eb t ≤ Eb 0 * Real.exp (-2 * lam1 * (1 - Sbar * Real.sqrt (2 * μ₀ / Λcrust)) * t)) ∧
    (∀ r' ∈ Icc (0 : ℝ) Rstar,
      (2 / 5 : ℝ) * ηc ≤ solidBallInhomogEta ηc Rstar r' ∧
      solidBallInhomogEta ηc Rstar r' ≤ ηc) ∧
    (∀ χpos : ℝ, 0 < χpos → ∀ Ω' : Vec3,
      (∀ x : Vec3, vnormSq x = Rc ^ 2 → ηc • (-(1 / χpos) • rigidVel Ω' x) = 0) → Ω' = 0) ∧
    (∀ a k : ℝ, a ≠ 0 → k ≠ 0 →
      poloidalDetL1 a k = poloidalReduced a k / (a ^ 2 * k ^ 3) ∧
      (poloidalReduced a k = 0 →
        toroidalDetL1 a k =
          (k * (1 - a ^ 3 * k ^ 2) * Real.cos (k * (1 - a))) / (a ^ 2 * k ^ 4))) ∧
    (∀ a ∈ Ioo (0 : ℝ) 1,
      ∃! k : ℝ, k ∈ Ioo Real.pi (Real.pi / (1 - a)) ∧ poloidalPhaseFn a k = Real.pi) ∧
    (∃! astar : ℝ, astar ∈ Ioo (0 : ℝ) 1 ∧
      (∃ k : ℝ, k ∈ Ioo Real.pi (Real.pi / (1 - astar)) ∧
        poloidalPhaseFn astar k = Real.pi ∧
        poloidalDetL1 astar k = 0 ∧
        toroidalDetL1 astar k = 0 ∧
        astar ^ 3 * k ^ 2 = 1) ∧
      (0.418739973 : ℝ) < astar ∧ astar < (0.418739974 : ℝ)) := by
  sorry

/-- **Theorem 4(b)** (Exact Global Optimality and Attainment of the Spectral-Gap-Coupled
Energy--Helicity Survival Floor `y_*(χ₀, τ)` Over Piecewise-Differentiable Admissible Scalar
Trajectories Across Regimes A/B/C, Exact `C¹` Phase Transition at `χ₀ = 1/2` in `τ_kill(χ₀)`,
and Discrete-Spectrum `𝕋³_L` Mode-Gap Late-Time Crossover, Eqs. 6.3--6.5 and Remark 6.1).
Unconditional statement for the scalar optimal-control problem over `AdmissibleScalarTraj`;
clause (6) assumes the `𝕋³_L` differential inequality `G' + 2G ≥ 0` for `G = h - 2^{-1/2} y`. -/
theorem theorem4b_coupled_survival_floor_optimality_and_phase_transition :
    (∀ τ ≥ 0, ∀ traj : AdmissibleScalarTraj 1 τ, traj.y τ = Real.exp (-2 * τ)) ∧
    (∀ χ₀ τ : ℝ, 0 < χ₀ → χ₀ < 1 → 0 < τ →
      ((χ₀ ≤ 1 / 2 ∧ τ < χ₀ ^ 2) ∨ (1 / 2 < χ₀ ∧ τ ≤ tauSw χ₀)) →
      (∀ traj : AdmissibleScalarTraj χ₀ τ, unconstrainedFloor χ₀ τ ≤ traj.y τ) ∧
      (∃ traj : AdmissibleScalarTraj χ₀ τ, traj.y τ = unconstrainedFloor χ₀ τ)) ∧
    (∀ χ₀ τ : ℝ, 1 / 2 < χ₀ → χ₀ < 1 → tauSw χ₀ < τ → τ < tauKill χ₀ →
      ∃! sstar : ℝ, sstar ∈ Ioo (0 : ℝ) (min τ (1 / 4 : ℝ)) ∧
        coupledRootLHS τ sstar = 1 - χ₀ ∧
        (∀ traj : AdmissibleScalarTraj χ₀ τ, coupledFloorAt τ sstar ≤ traj.y τ) ∧
        (∃ traj : AdmissibleScalarTraj χ₀ τ, traj.y τ = coupledFloorAt τ sstar)) ∧
    (∀ χ₀ ∈ Ioo (0 : ℝ) 1, ∀ τ : ℝ, tauKill χ₀ ≤ τ → ∀ ε > 0,
      ∃ traj : AdmissibleScalarTraj χ₀ τ, 0 < traj.y τ ∧ traj.y τ < ε) ∧
    (∀ a > 0, ∃ traj : AdmissibleScalarTraj 0 a, traj.y a = 0) ∧
    (tauKill 0 = 0 ∧
      tauKill (1 / 2) = 1 / 4 ∧
      (∀ χ₀ < 1, HasDerivAt tauKill
        (if χ₀ ≤ 1 / 2 then 2 * χ₀ else 1 / (2 * (1 - χ₀))) χ₀) ∧
      StrictMonoOn tauKill (Ico (0 : ℝ) 1) ∧
      Tendsto tauKill (𝓝[<] (1 : ℝ)) atTop ∧
      (∀ χ₀ ∈ Ioo (1 / 2 : ℝ) 1, tauSw χ₀ < tauKill χ₀)) ∧
    ((∀ {χ₀ τ : ℝ} {y h G' : ℝ → ℝ},
      0 ≤ τ → 1 / Real.sqrt 2 < χ₀ →
      ContinuousOn y (Icc 0 τ) → ContinuousOn h (Icc 0 τ) →
      y 0 = 1 → h 0 = χ₀ → h τ ≤ y τ →
      (∀ s ∈ Ioo 0 τ, HasDerivAt (fun t => h t - (1 / Real.sqrt 2) * y t) (G' s) s) →
      (∀ s ∈ Ioo 0 τ, 0 ≤ G' s + 2 * (h s - (1 / Real.sqrt 2) * y s)) →
      torusModeGapFloor χ₀ τ ≤ y τ) ∧
     (∀ χ₀ ∈ Ioo (1 / Real.sqrt 2) 1, torusModeGapFloor χ₀ 0 < χ₀) ∧
     (∀ τ : ℝ, torusCrossoverTau < τ →
      ∃ δ > 0, ∀ χ₀ ∈ Ioo (1 - δ) 1,
        1 / 2 < χ₀ ∧ tauSw χ₀ < τ ∧ τ < tauKill χ₀ ∧
        ∀ sstar ∈ Ioo (0 : ℝ) (min τ (1 / 4 : ℝ)),
          coupledRootLHS τ sstar = 1 - χ₀ →
          coupledFloorAt τ sstar < torusModeGapFloor χ₀ τ)) := by
  sorry

/-- **Theorem 4(a,c)** (Unconstrained Closed-Domain Survival Floor Without Spectral Gap and
Pointwise Open Vacuum-Exterior Mie-Gauge Hall Helicity Flux Identity, Eqs. 6.2 and 6.6).
Assumes `0 ≤ χ₀ ≤ 1`, `0 ≤ τ < χ₀²`; `C¹` `y, h` on `[0, τ]` with `y(0) = 1`, `h(0) = χ₀`,
`0 ≤ y`, `h ≤ y`, `y' = -q` for continuous nonnegative `q`, continuous `h'` with
`-√(2 q y) ≤ h'`; and unit vector `rhat` orthogonal to `ve` and `Ap`. -/
theorem theorem4ac_unconstrained_floor_and_open_flux
    {χ₀ τ : ℝ} {y h q h' : ℝ → ℝ}
    (hχ0 : 0 ≤ χ₀) (hχ1 : χ₀ ≤ 1) (hτ0 : 0 ≤ τ) (hτ_lt : τ < χ₀ ^ 2)
    (hy_zero : y 0 = 1) (hh_zero : h 0 = χ₀)
    (hy_cont : ContinuousOn y (Icc 0 τ))
    (hh_cont : ContinuousOn h (Icc 0 τ))
    (hy_nonneg : ∀ s ∈ Icc 0 τ, 0 ≤ y s)
    (hh_le_y : ∀ s ∈ Icc 0 τ, h s ≤ y s)
    (hy_deriv : ∀ s ∈ Icc 0 τ, HasDerivAt y (-q s) s)
    (hh_deriv : ∀ s ∈ Icc 0 τ, HasDerivAt h (h' s) s)
    (hq_cont : ContinuousOn q (Icc 0 τ))
    (hh'_cont : ContinuousOn h' (Icc 0 τ))
    (hq_nonneg : ∀ s ∈ Icc 0 τ, 0 ≤ q s)
    (hh'_ge : ∀ s ∈ Icc 0 τ, -Real.sqrt (2 * q s * y s) ≤ h' s)
    (η Br : ℝ) (rhat Jpar ve Ap : Vec3)
    (hr : IsUnitVec rhat) (hve : dotProduct ve rhat = 0) (hAp : dotProduct Ap rhat = 0) :
    unconstrainedFloor χ₀ τ ≤ y τ ∧
    -2 * dotProduct (crossProduct (η • Jpar - Br • crossProduct ve rhat) Ap) rhat =
      -2 * η * dotProduct (crossProduct Jpar Ap) rhat + 2 * Br * dotProduct ve Ap := by
  sorry

/-- **Theorem 5** (Meissner Green's-Kernel Heating Floor, Four-Way Radial Orthogonal Partition,
Thin-Crust `1 / (15 ε³)` Amplification, and Derived Three-Mode Zero-Core-Assumption Vector
and Aligned Core-Penetration Bounds, Eqs. 7.3--7.4, 7.6--7.10).
Assumes `ℓ ≥ 1`, `μ₀ > 0`, `0 < Rc < Rstar`, `Q_extra ≥ 0`; continuous strictly positive radial
resistivity `η` on `[Rc, Rstar]`; `C²` radial profile `u` obeying the outer Robin condition
and boundary multipole traces `BlmStar, BlmCore`; Euler--Lagrange minimizer `L1_upen` and `C²`
excess perturbation `δu` vanishing at `Rc, Rstar` with `δu'(Rstar) = 0`; and three `C²` dipole
radial profiles `udip : Fin 3 → ℝ → ℝ` obeying the outer Robin condition and matching surface
and core dipole moment vectors `msurf` and `mcore` (with `|msurf| > 0` assumed only in the
final aligned-projection clause Eq. 7.10). -/
theorem theorem5_meissner_heating_floor_and_core_penetration
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {μ₀ Rc Rstar BlmStar BlmCore Q_extra c_el : ℝ}
    (hμ : 0 < μ₀) (hRc : 0 < Rc) (hRcR : Rc < Rstar) (hQ_extra : 0 ≤ Q_extra)
    {η u u' u'' L1_upen δu δu' δu'' : ℝ → ℝ}
    (hη_cont : ContinuousOn η (Icc Rc Rstar))
    (hη_pos : ∀ r ∈ Icc Rc Rstar, 0 < η r)
    (hu : ∀ r ∈ Icc Rc Rstar, HasDerivAt u (u' r) r)
    (hu' : ∀ r ∈ Icc Rc Rstar, HasDerivAt u' (u'' r) r)
    (hu'_cont : ContinuousOn u' (Icc Rc Rstar))
    (hu''_cont : ContinuousOn u'' (Icc Rc Rstar))
    (h_robin : u' Rstar + ((ℓ : ℝ) / Rstar) * u Rstar = 0)
    (hBstar : u Rstar = Rstar ^ 2 * BlmStar / ((ℓ : ℝ) * ((ℓ : ℝ) + 1)))
    (hBcore : u Rc = Rc ^ 2 * BlmCore / ((ℓ : ℝ) * ((ℓ : ℝ) + 1)))
    (h_el : ∀ r ∈ Icc Rc Rstar, L1_upen r = c_el * (meissnerKernel 1 Rc r / η r))
    (hδu : ∀ r ∈ Icc Rc Rstar, HasDerivAt δu (δu' r) r)
    (hδu' : ∀ r ∈ Icc Rc Rstar, HasDerivAt δu' (δu'' r) r)
    (hδu'_cont : ContinuousOn δu' (Icc Rc Rstar))
    (hδu''_cont : ContinuousOn δu'' (Icc Rc Rstar))
    (hδ_in : δu Rc = 0) (hδ_out : δu Rstar = 0) (hδ'_out : δu' Rstar = 0)
    {udip udip' udip'' : Fin 3 → ℝ → ℝ} {msurf mcore : Vec3}
    (hud : ∀ i : Fin 3, ∀ r ∈ Icc Rc Rstar, HasDerivAt (udip i) (udip' i r) r)
    (hud' : ∀ i : Fin 3, ∀ r ∈ Icc Rc Rstar, HasDerivAt (udip' i) (udip'' i r) r)
    (hud'_cont : ∀ i : Fin 3, ContinuousOn (udip' i) (Icc Rc Rstar))
    (hud''_cont : ∀ i : Fin 3, ContinuousOn (udip'' i) (Icc Rc Rstar))
    (hd_robin : ∀ i : Fin 3, udip' i Rstar + (1 / Rstar) * udip i Rstar = 0)
    (hd_Bstar : ∀ i : Fin 3, udip i Rstar = μ₀ * msurf i / (2 * Real.sqrt (3 * Real.pi) * Rstar))
    (hd_Bcore : ∀ i : Fin 3, udip i Rc = μ₀ * mcore i / (2 * Real.sqrt (3 * Real.pi) * Rc)) :
    let Q_dip : ℝ :=
      ∑ i : Fin 3, (2 / μ₀ ^ 2) * (∫ r in Rc..Rstar, η r * (mieRadialOp 1 (udip i) (udip'' i) r) ^ 2)
    let Q_ohm : ℝ := Q_dip + Q_extra
    modePenMinHeating ℓ μ₀ Rc Rstar η BlmStar BlmCore ≤
      ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / μ₀ ^ 2) *
        (∫ r in Rc..Rstar, η r * (mieRadialOp ℓ u u'' r) ^ 2) ∧
    ((∫ r in Rc..Rstar, η r * (L1_upen r + mieRadialOp 1 δu δu'' r) ^ 2) =
      (∫ r in Rc..Rstar, η r * (L1_upen r) ^ 2) +
      (∫ r in Rc..Rstar, η r * (mieRadialOp 1 δu δu'' r) ^ 2)) ∧
    (Rstar ^ 5 / 5) / dipoleGeomFactor Rc Rstar = thinCrustAmpRatio Rc Rstar ∧
    (let eps := (Rstar - Rc) / Rstar
     eps ≤ 1 / 2 →
      |thinCrustAmpRatio Rc Rstar - (1 / (15 * eps ^ 3) + 2 / (15 * eps ^ 2) + 13 / (75 * eps))| ≤ 1) ∧
    dipolePenMinHeating Rc Rstar η msurf mcore ≤ Q_dip ∧
    vnorm (msurf - mcore) ≤
      Real.sqrt (2 * Real.pi / 3) * Real.sqrt (resistanceIntegral 1 η Rc Rstar * Q_ohm) ∧
    (0 < vnorm msurf →
      let Bp_surf : ℝ := μ₀ * vnorm msurf / (2 * Real.pi * Rstar ^ 3)
      let Qdip_min : ℝ := dipoleMinHeating μ₀ Rc Rstar Bp_surf η
      let mcore_proj : ℝ := dotProduct mcore msurf / vnorm msurf
      let Bp_core : ℝ := μ₀ * mcore_proj / (2 * Real.pi * Rc ^ 3)
      1 - Real.sqrt (Q_ohm / Qdip_min) ≤ mcore_proj / vnorm msurf ∧
      (Rstar / Rc) ^ 3 * Bp_surf * (1 - Real.sqrt (Q_ohm / Qdip_min)) ≤ Bp_core) := by
  sorry

end HallOhmCrustLaw.Paper
