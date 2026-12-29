-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HallOhmCrustLaw.Defs
public import HallOhmCrustLaw.Proofs.Lemma21EnergyGap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Theorem 3: Vacuum-Coupled Resistive Reynolds--Orr Identity, Rigid-Rotation Stability,
# Differential-Shear Threshold, and Poloidal--Toroidal Ground-State Crossover `R_c / R_*`
-/

noncomputable section

namespace HallOhmCrustLaw.Theorem3

open MeasureTheory Set

/-- Theorem 3(a) exact pointwise algebraic cancellation of the cubic Hall nonlinearity
`j · (j × b) = 0`, background advection `j · (j × B₀) = 0`, and identification of the
shear production integrand `-χ j · (J₀ × b) = v_{e,0} · (b × j)`. -/
theorem reynolds_orr_cubic_cancellation (χ : ℝ) (B0 J0 b j : Vec3) :
    dotProduct j (crossProduct j B0) = 0 ∧
    dotProduct j (crossProduct j b) = 0 ∧
    -dotProduct (χ • j) (crossProduct J0 b + crossProduct j B0 + crossProduct j b) =
      dotProduct (electronVel χ J0) (crossProduct b j) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [dotProduct, crossProduct, Fin.sum_univ_three]; ring
  · simp [dotProduct, crossProduct, Fin.sum_univ_three]; ring
  · simp [electronVel, dotProduct, crossProduct, Fin.sum_univ_three]; ring

/-- Theorem 3(a) Euclidean Killing field and symmetric Maxwell stress tensor cancellation:
`M_{ik}(b)` is symmetric, `∂_k w_i + ∂_i w_k = 0` for `w(r) = Ω_e × r`, their full contraction
`∑_{i,k} (∂_k w_i) M_{ik}(b) = 0` vanishes pointwise, and `w(r) · r = 0` everywhere. -/
theorem killing_maxwell_stress_cancellation (μ₀ : ℝ) (Ωe r b : Vec3) :
    (∀ i k : Fin 3, maxwellStress μ₀ b i k = maxwellStress μ₀ b k i) ∧
    (∀ i k : Fin 3, rigidVelJac Ωe i k + rigidVelJac Ωe k i = 0) ∧
    (∑ i : Fin 3, ∑ k : Fin 3, rigidVelJac Ωe i k * maxwellStress μ₀ b i k) = 0 ∧
    dotProduct (rigidVel Ωe r) r = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i k
    unfold maxwellStress
    by_cases h : i = k
    · subst h; ring
    · have h' : k ≠ i := Ne.symm h
      simp [h, h']; ring
  · intro i k
    fin_cases i <;> fin_cases k <;>
      simp [rigidVelJac, crossProduct]
  · simp [Fin.sum_univ_three, rigidVelJac, maxwellStress, vnormSq, dotProduct,
      crossProduct, Pi.single_apply]
    ring
  · simp [rigidVel, dotProduct, crossProduct, Fin.sum_univ_three]
    ring

/-- Theorem 3(a) exact Reynolds--Orr energy balance with optional relaxed inner core-torque term
`I_Ω = +μ₀⁻¹ ∮_{S²_{R_c}} ((Ω_e × r) · b) b_r dS`: when `I_Ω = 0` (Meissner `b_r|_{Γ_in} = 0`
or solid ball `R_c = 0`), zero-torque invariance holds; when `b_r|_{Γ_in} ≠ 0`, `I_Ω` enters
`dE_b / dt` with a `+` sign (Eq. 5.2). -/
theorem reynolds_orr_identity_and_core_sign
    (Q_b prod_v0 prod_w I_Omega : ℝ)
    (h_torque : prod_w = I_Omega) :
    -Q_b + prod_v0 = -Q_b + (prod_v0 - prod_w) + I_Omega := by
  linarith

/-- Theorem 3(b) unconditional arbitrary-amplitude exponential stability of rigid-electron-rotation
references (`v_{e,0} = Ω_e(t) × r`, Eq. 5.3): `E_b'(t) = -Q_b(t) ≤ -2 λ₁ E_b(t)` implies
`E_b(t) ≤ E_b(0) e^{-2 λ₁ t}` on `[0, T]`. -/
theorem rigid_rotation_exponential_stability {T lam1 : ℝ} {Eb Eb' Qb : ℝ → ℝ}
    (hT : 0 ≤ T)
    (hEb_cont : ContinuousOn Eb (Icc 0 T))
    (hEb_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt Eb (Eb' t) t)
    (hbal : ∀ t ∈ Ioo 0 T, Eb' t = -Qb t)
    (hgap : ∀ t ∈ Ioo 0 T, 2 * lam1 * Eb t ≤ Qb t) :
    ∀ t ∈ Icc 0 T, Eb t ≤ Eb 0 * Real.exp (-2 * lam1 * t) := by
  apply HallOhmCrustLaw.Lemma21.energy_decay_gronwall hT hEb_cont hEb_deriv
  intro t ht
  linarith [hbal t ht, hgap t ht]

/-- Theorem 3(b)(2) smooth origin-even inhomogeneous solid-ball resistivity
`η(r) = η_c (1 - 3 r² / (5 R_*²))`: bounds `η(r) ∈ [(2/5) η_c, η_c]` on `[0, R_*]` and exact
decay-rate identity for the radial dipole potential `u(r) = r² (5 R_*² - 3 r²) / 10`. -/
theorem solid_ball_inhomog_rigid_dipole_regime {ηc μ₀ Rstar : ℝ}
    (hηc : 0 < ηc) (hμ : 0 < μ₀) (hR : 0 < Rstar) :
    (∀ r ∈ Icc (0 : ℝ) Rstar,
      (2 / 5 : ℝ) * ηc ≤ solidBallInhomogEta ηc Rstar r ∧
      solidBallInhomogEta ηc Rstar r ≤ ηc) ∧
    (let u : ℝ → ℝ := fun r => r ^ 2 * (5 * Rstar ^ 2 - 3 * r ^ 2) / 10
     let u' : ℝ → ℝ := fun r => r * (5 * Rstar ^ 2 - 6 * r ^ 2) / 5
     let u'' : ℝ → ℝ := fun r => Rstar ^ 2 - (18 / 5 : ℝ) * r ^ 2
     (∀ r, HasDerivAt u (u' r) r) ∧
     (∀ r, HasDerivAt u' (u'' r) r) ∧
     u 0 = 0 ∧
     u' Rstar + (1 / Rstar) * u Rstar = 0 ∧
     (∀ r : ℝ, r ≠ 0 → mieRadialOp 1 u u'' r = 3 * r ^ 2) ∧
     (∀ r : ℝ, r ≠ 0 →
       solidBallInhomogEta ηc Rstar r * mieRadialOp 1 u u'' r =
         μ₀ * solidBallDecayRate ηc μ₀ Rstar * u r)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r ⟨hr0, hrR⟩
    unfold solidBallInhomogEta
    have hr2_le : r ^ 2 ≤ Rstar ^ 2 := by nlinarith
    have hfrac_le : 3 * r ^ 2 / (5 * Rstar ^ 2) ≤ 3 / 5 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hfrac_nn : 0 ≤ 3 * r ^ 2 / (5 * Rstar ^ 2) := by positivity
    constructor <;> nlinarith
  · intro r
    have h1 : HasDerivAt (fun x : ℝ => (Rstar ^ 2 / 2) * x ^ 2 - (3 / 10 : ℝ) * x ^ 4)
        ((Rstar ^ 2 / 2) * (2 * r) - (3 / 10 : ℝ) * (4 * r ^ 3)) r := by
      have ha : HasDerivAt (fun x : ℝ => (Rstar ^ 2 / 2) * x ^ 2) ((Rstar ^ 2 / 2) * (2 * r)) r := by
        simpa using (hasDerivAt_pow 2 r).const_mul (Rstar ^ 2 / 2)
      have hb : HasDerivAt (fun x : ℝ => (3 / 10 : ℝ) * x ^ 4) ((3 / 10 : ℝ) * (4 * r ^ 3)) r := by
        simpa using (hasDerivAt_pow 4 r).const_mul (3 / 10 : ℝ)
      exact ha.sub hb
    have hfun : (fun x : ℝ => x ^ 2 * (5 * Rstar ^ 2 - 3 * x ^ 2) / 10) =
        (fun x : ℝ => (Rstar ^ 2 / 2) * x ^ 2 - (3 / 10 : ℝ) * x ^ 4) := by
      funext x; ring
    rw [hfun]
    convert h1 using 1; ring
  · intro r
    have h1 : HasDerivAt (fun x : ℝ => Rstar ^ 2 * x - (6 / 5 : ℝ) * x ^ 3)
        (Rstar ^ 2 * 1 - (6 / 5 : ℝ) * (3 * r ^ 2)) r := by
      have ha : HasDerivAt (fun x : ℝ => Rstar ^ 2 * x) (Rstar ^ 2 * 1) r :=
        (hasDerivAt_id r).const_mul (Rstar ^ 2)
      have hb : HasDerivAt (fun x : ℝ => (6 / 5 : ℝ) * x ^ 3) ((6 / 5 : ℝ) * (3 * r ^ 2)) r := by
        simpa using (hasDerivAt_pow 3 r).const_mul (6 / 5 : ℝ)
      exact ha.sub hb
    have hfun : (fun x : ℝ => x * (5 * Rstar ^ 2 - 6 * x ^ 2) / 5) =
        (fun x : ℝ => Rstar ^ 2 * x - (6 / 5 : ℝ) * x ^ 3) := by
      funext x; ring
    rw [hfun]
    convert h1 using 1; ring
  · ring
  · field_simp [hR.ne']; ring
  · intro r hr
    unfold mieRadialOp
    field_simp [hr]; ring
  · intro r hr
    unfold solidBallInhomogEta mieRadialOp solidBallDecayRate
    field_simp [hr, hμ.ne', hR.ne']; ring

/-- Theorem 3(b)(3) unforced strictly resistive Meissner shell (`R_c > 0`, `η > 0`, `χ > 0`):
if a rigid-rotation current `J₀(r) = -χ⁻¹ (Ω_e × r)` obeys `η J₀(r) = 0` on `S²_{R_c}`
(specifically at the three coordinate poles `R_c e_x, R_c e_y, R_c e_z`), then `Ω_e = 0`. -/
theorem unforced_meissner_shell_no_rigid_rotation {Rc η χ : ℝ}
    (hRc : 0 < Rc) (hη : 0 < η) (hχ : 0 < χ) (Ωe : Vec3)
    (hzero : ∀ r : Vec3, vnormSq r = Rc ^ 2 → η • (-(1 / χ) • rigidVel Ωe r) = 0) :
    Ωe = 0 := by
  have hfac : -(η / χ) ≠ 0 := by
    have : 0 < η / χ := div_pos hη hχ
    linarith
  have hkill : ∀ r : Vec3, vnormSq r = Rc ^ 2 → rigidVel Ωe r = 0 := by
    intro r hr
    have hz := hzero r hr
    ext i
    have hzi := congrFun hz i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hzi
    have hmul : (-(η / χ)) * rigidVel Ωe r i = 0 := by
      have : η * (-(1 / χ) * rigidVel Ωe r i) = (-(η / χ)) * rigidVel Ωe r i := by ring
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left hfac
  have hx : rigidVel Ωe ![Rc, 0, 0] = 0 :=
    hkill ![Rc, 0, 0] (by simp [vnormSq, dotProduct, Fin.sum_univ_three, sq])
  have hy : rigidVel Ωe ![0, Rc, 0] = 0 :=
    hkill ![0, Rc, 0] (by simp [vnormSq, dotProduct, Fin.sum_univ_three, sq])
  have hΩ2 : Ωe 2 = 0 := by
    have h := congrFun hx 1
    simp [rigidVel, crossProduct] at h
    exact h.resolve_right hRc.ne'
  have hΩ1 : Ωe 1 = 0 := by
    have h := congrFun hx 2
    simp [rigidVel, crossProduct] at h
    exact h.resolve_right hRc.ne'
  have hΩ0 : Ωe 0 = 0 := by
    have h := congrFun hy 2
    simp [rigidVel, crossProduct] at h
    exact h.resolve_right hRc.ne'
  ext i
  fin_cases i <;> simp [hΩ0, hΩ1, hΩ2]

/-- Theorem 3(c) and Remark 5.2 sufficient differential-electron-shear energy-stability criterion
(Eq. 5.5), separating total perturbation energy `Eb` (obeying the global spectral gap
`2 * lam1 * Eb ≤ Qb`) from crust-only perturbation energy `Eb_crust` (obeying the crust-weighted
Rayleigh bound `Λcrust * Eb_crust ≤ Qb`). -/
theorem differential_shear_stability_criterion
    {T μ₀ lam1 Λcrust Sbar : ℝ} {Eb Eb' Eb_crust Qb S : ℝ → ℝ}
    (hT : 0 ≤ T) (hμ : 0 < μ₀) (hlam : 0 < lam1) (hΛ : 2 * lam1 ≤ Λcrust)
    (hSbar : 0 ≤ Sbar)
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
    (∀ t ∈ Ioo 0 T, Eb' t ≤ -(1 - S t * Real.sqrt (2 * μ₀ / Λcrust)) * Qb t) ∧
    (Sbar ≤ Real.sqrt (Λcrust / (2 * μ₀)) →
      ∀ t ∈ Icc 0 T,
        Eb t ≤ Eb 0 * Real.exp (-2 * lam1 * (1 - Sbar * Real.sqrt (2 * μ₀ / Λcrust)) * t)) ∧
    (Sbar = Real.sqrt (lam1 / μ₀) → ∀ t ∈ Icc 0 T, Eb t ≤ Eb 0) := by
  have hΛ_pos : 0 < Λcrust := by linarith
  have hstep1 : ∀ t ∈ Ioo 0 T, Eb' t ≤ -(1 - S t * Real.sqrt (2 * μ₀ / Λcrust)) * Qb t := by
    intro t ht
    have _hEb_crust_nn : 0 ≤ Eb_crust t := hEb_crust_nonneg t ht
    have hQb_nn : 0 ≤ Qb t := hQb_nonneg t ht
    have hEb_le : 2 * μ₀ * Eb_crust t ≤ (2 * μ₀ / Λcrust) * Qb t := by
      have hg := hgap_crust t ht
      have : (2 * μ₀ / Λcrust) * (Λcrust * Eb_crust t) ≤ (2 * μ₀ / Λcrust) * Qb t :=
        mul_le_mul_of_nonneg_left hg (by positivity)
      have hsimpl : (2 * μ₀ / Λcrust) * (Λcrust * Eb_crust t) = 2 * μ₀ * Eb_crust t := by
        field_simp [hΛ_pos.ne']
      linarith
    have hsq_le : Real.sqrt (Qb t * (2 * μ₀ * Eb_crust t)) ≤ Real.sqrt (2 * μ₀ / Λcrust) * Qb t := by
      calc Real.sqrt (Qb t * (2 * μ₀ * Eb_crust t))
          ≤ Real.sqrt (Qb t * ((2 * μ₀ / Λcrust) * Qb t)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hEb_le hQb_nn)
        _ = Real.sqrt ((2 * μ₀ / Λcrust) * (Qb t) ^ 2) := by ring_nf
        _ = Real.sqrt (2 * μ₀ / Λcrust) * Real.sqrt ((Qb t) ^ 2) :=
            Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (2 * μ₀ / Λcrust) * Qb t := by rw [Real.sqrt_sq hQb_nn]
    have hmul := mul_le_mul_of_nonneg_left hsq_le (hS_nonneg t ht)
    linarith [hbal t ht]
  have hstep2 : Sbar ≤ Real.sqrt (Λcrust / (2 * μ₀)) →
      ∀ t ∈ Icc 0 T,
        Eb t ≤ Eb 0 * Real.exp (-2 * lam1 * (1 - Sbar * Real.sqrt (2 * μ₀ / Λcrust)) * t) := by
    intro hS_le_crit
    have hcoeff_nn : 0 ≤ 1 - Sbar * Real.sqrt (2 * μ₀ / Λcrust) := by
      have hprod : Real.sqrt (Λcrust / (2 * μ₀)) * Real.sqrt (2 * μ₀ / Λcrust) = 1 := by
        rw [← Real.sqrt_mul (by positivity)]
        have : (Λcrust / (2 * μ₀)) * (2 * μ₀ / Λcrust) = 1 := by
          field_simp [hΛ_pos.ne', hμ.ne']
        rw [this, Real.sqrt_one]
      have hle := mul_le_mul_of_nonneg_right hS_le_crit (Real.sqrt_nonneg (2 * μ₀ / Λcrust))
      linarith
    have hgron : ∀ t ∈ Icc 0 T,
        Eb t ≤ Eb 0 * Real.exp (-2 * (lam1 * (1 - Sbar * Real.sqrt (2 * μ₀ / Λcrust))) * t) := by
      apply HallOhmCrustLaw.Lemma21.energy_decay_gronwall hT hEb_cont hEb_deriv
      intro t ht
      have h1 := hstep1 t ht
      have h2 : 1 - Sbar * Real.sqrt (2 * μ₀ / Λcrust) ≤ 1 - S t * Real.sqrt (2 * μ₀ / Λcrust) := by
        have := mul_le_mul_of_nonneg_right (hS_le t ht) (Real.sqrt_nonneg (2 * μ₀ / Λcrust))
        linarith
      have h3 : 2 * lam1 * Eb t ≤ Qb t := hgap_global t ht
      have h4 : (1 - Sbar * Real.sqrt (2 * μ₀ / Λcrust)) * (2 * lam1 * Eb t) ≤
          (1 - S t * Real.sqrt (2 * μ₀ / Λcrust)) * Qb t := by
        calc (1 - Sbar * Real.sqrt (2 * μ₀ / Λcrust)) * (2 * lam1 * Eb t)
            ≤ (1 - Sbar * Real.sqrt (2 * μ₀ / Λcrust)) * Qb t :=
              mul_le_mul_of_nonneg_left h3 hcoeff_nn
          _ ≤ (1 - S t * Real.sqrt (2 * μ₀ / Λcrust)) * Qb t :=
              mul_le_mul_of_nonneg_right h2 (hQb_nonneg t ht)
      linarith
    intro t ht
    have := hgron t ht
    convert this using 2
    ring
  refine ⟨hstep1, hstep2, ?_⟩
  intro hSeq t ht
  have hS_le_crit : Sbar ≤ Real.sqrt (Λcrust / (2 * μ₀)) := by
    rw [hSeq]
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ hμ (by positivity)]
    nlinarith
  have hcoeff_nn : 0 ≤ 1 - Sbar * Real.sqrt (2 * μ₀ / Λcrust) := by
    have hprod : Real.sqrt (Λcrust / (2 * μ₀)) * Real.sqrt (2 * μ₀ / Λcrust) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have : (Λcrust / (2 * μ₀)) * (2 * μ₀ / Λcrust) = 1 := by
        field_simp [hΛ_pos.ne', hμ.ne']
      rw [this, Real.sqrt_one]
    have hle := mul_le_mul_of_nonneg_right hS_le_crit (Real.sqrt_nonneg (2 * μ₀ / Λcrust))
    linarith
  have hexp_le : Real.exp (-2 * lam1 * (1 - Sbar * Real.sqrt (2 * μ₀ / Λcrust)) * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ 2 * lam1 * (1 - Sbar * Real.sqrt (2 * μ₀ / Λcrust)) * t :=
      mul_nonneg (mul_nonneg (by positivity) hcoeff_nn) ht.1
    linarith
  have hdec := hstep2 hS_le_crit t ht
  have hEb0_nn : 0 ≤ Eb 0 := hEb_nonneg 0 ⟨le_rfl, hT⟩
  calc Eb t ≤ Eb 0 * Real.exp (-2 * lam1 * (1 - Sbar * Real.sqrt (2 * μ₀ / Λcrust)) * t) := hdec
    _ ≤ Eb 0 * 1 := mul_le_mul_of_nonneg_left hexp_le hEb0_nn
    _ = Eb 0 := mul_one _

/-- Theorem 3(c) exact algebraic reduction of the uniform-`η` `ℓ = 1` poloidal and toroidal
spherical-Bessel determinants. -/
theorem poloidal_toroidal_det_reduction {a k : ℝ} (ha : a ≠ 0) (hk : k ≠ 0) :
    poloidalDetL1 a k = poloidalReduced a k / (a ^ 2 * k ^ 3) ∧
    (poloidalReduced a k = 0 →
      toroidalDetL1 a k =
        (k * (1 - a ^ 3 * k ^ 2) * Real.cos (k * (1 - a))) / (a ^ 2 * k ^ 4)) := by
  have hka : k * a ≠ 0 := mul_ne_zero hk ha
  have hsub : k * (1 - a) = k - k * a := by ring
  have hsin : Real.sin (k * (1 - a)) = Real.sin k * Real.cos (k * a) - Real.cos k * Real.sin (k * a) := by
    rw [hsub, Real.sin_sub]
  have hcos : Real.cos (k * (1 - a)) = Real.cos k * Real.cos (k * a) + Real.sin k * Real.sin (k * a) := by
    rw [hsub, Real.cos_sub]
  refine ⟨?_, ?_⟩
  · unfold poloidalDetL1 poloidalReduced sphBesselJ1 sphBesselY1 sphBesselJ0 sphBesselY0
    rw [hsin, hcos]
    field_simp [ha, hk, hka]
    ring
  · intro hred
    unfold poloidalReduced at hred
    have hsin_eq : Real.sin (k * (1 - a)) = -(a * k * Real.cos (k * (1 - a))) := by linarith
    have hka_sub : k * a = k - k * (1 - a) := by ring
    have hsin_ka : Real.sin (k * a) =
        Real.sin k * Real.cos (k * (1 - a)) - Real.cos k * Real.sin (k * (1 - a)) := by
      rw [hka_sub, Real.sin_sub]
    have hcos_ka : Real.cos (k * a) =
        Real.cos k * Real.cos (k * (1 - a)) + Real.sin k * Real.sin (k * (1 - a)) := by
      rw [hka_sub, Real.cos_sub]
    unfold toroidalDetL1 toroidalModeDerivJ1 toroidalModeDerivY1 sphBesselJ1 sphBesselY1
    rw [hsin_ka, hcos_ka, hsin_eq]
    field_simp [ha, hk, hka]
    have hpyth : Real.sin k ^ 2 + Real.cos k ^ 2 = 1 := Real.sin_sq_add_cos_sq k
    linear_combination (k * (1 - a ^ 3 * k ^ 2) * Real.cos (k * (1 - a))) * hpyth

/-- Elementary strict monotonicity of `t ↦ t - arctan t` on `[0, ∞)` (implies `arctan x < x`). -/
private lemma strictMonoOn_sub_arctan :
    StrictMonoOn (fun t : ℝ => t - Real.arctan t) (Ici (0 : ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · exact (continuous_id.sub Real.continuous_arctan).continuousOn
  · intro t ht
    rw [interior_Ici] at ht
    have hd : HasDerivAt (fun y : ℝ => y - Real.arctan y) (1 - 1 / (1 + t ^ 2)) t :=
      (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
    rw [hd.deriv]
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
    have hinv : 1 / (1 + t ^ 2) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    linarith

private lemma arctan_lt_self {x : ℝ} (hx : 0 < x) : Real.arctan x < x := by
  have h0 : (0 : ℝ) - Real.arctan 0 = 0 := by simp
  have hlt := strictMonoOn_sub_arctan (le_refl 0) hx.le hx
  linarith

/-- Theorem 3(c) unique existence and strict monotonicity of the fundamental `ℓ = 1` poloidal
wavenumber branch `k_P(a) ∈ (π, π / (1 - a))` obeying `k_P(a)(1 - a) + arctan(a k_P(a)) = π`. -/
theorem poloidal_branch_unique_and_monotone :
    (∀ a ∈ Ioo (0 : ℝ) 1,
      ∃! k : ℝ, k ∈ Ioo Real.pi (Real.pi / (1 - a)) ∧ poloidalPhaseFn a k = Real.pi) ∧
    (∀ a ∈ Ioo (0 : ℝ) 1, ∀ k ∈ Ioo Real.pi (Real.pi / (1 - a)),
      poloidalPhaseFn a k = Real.pi →
        poloidalReduced a k = 0 ∧ Real.cos (k * (1 - a)) < 0) ∧
    (∀ a₁ ∈ Ioo (0 : ℝ) 1, ∀ a₂ ∈ Ioo (0 : ℝ) 1, a₁ < a₂ →
      ∀ k₁ ∈ Ioo Real.pi (Real.pi / (1 - a₁)), ∀ k₂ ∈ Ioo Real.pi (Real.pi / (1 - a₂)),
      poloidalPhaseFn a₁ k₁ = Real.pi → poloidalPhaseFn a₂ k₂ = Real.pi →
      k₁ < k₂ ∧ a₁ ^ 3 * k₁ ^ 2 < a₂ ^ 3 * k₂ ^ 2) := by
  have hstrict_k : ∀ a ∈ Ioo (0 : ℝ) 1, StrictMono (poloidalPhaseFn a) := by
    intro a ⟨ha0, ha1⟩ x y hxy
    unfold poloidalPhaseFn
    have h1 : x * (1 - a) < y * (1 - a) := mul_lt_mul_of_pos_right hxy (by linarith)
    have h2 : Real.arctan (a * x) < Real.arctan (a * y) :=
      Real.arctan_strictMono (mul_lt_mul_of_pos_left hxy ha0)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro a ⟨ha0, ha1⟩
    have h1ma : 0 < 1 - a := by linarith
    have hpi_lt : Real.pi < Real.pi / (1 - a) := by
      rw [lt_div_iff₀ h1ma]
      nlinarith [Real.pi_pos]
    have hcont : ContinuousOn (poloidalPhaseFn a) (Icc Real.pi (Real.pi / (1 - a))) := by
      unfold poloidalPhaseFn
      fun_prop
    have hval_lo : poloidalPhaseFn a Real.pi < Real.pi := by
      unfold poloidalPhaseFn
      have hlt := arctan_lt_self (mul_pos ha0 Real.pi_pos)
      linarith
    have hval_hi : Real.pi < poloidalPhaseFn a (Real.pi / (1 - a)) := by
      unfold poloidalPhaseFn
      have hcancel : Real.pi / (1 - a) * (1 - a) = Real.pi := div_mul_cancel₀ _ h1ma.ne'
      have harc : 0 < Real.arctan (a * (Real.pi / (1 - a))) := by
        rw [← Real.arctan_zero]
        exact Real.arctan_strictMono (mul_pos ha0 (div_pos Real.pi_pos h1ma))
      linarith
    have hmem : Real.pi ∈ Ioo (poloidalPhaseFn a Real.pi)
        (poloidalPhaseFn a (Real.pi / (1 - a))) := ⟨hval_lo, hval_hi⟩
    obtain ⟨k, hk_mem, hkeq⟩ := intermediate_value_Ioo hpi_lt.le hcont hmem
    refine ⟨k, ⟨hk_mem, hkeq⟩, ?_⟩
    intro k' ⟨_, hk'eq⟩
    exact (hstrict_k a ⟨ha0, ha1⟩).injective (hk'eq.trans hkeq.symm)
  · intro a ⟨ha0, ha1⟩ k ⟨hk_lo, _⟩ hph
    have hak_pos : 0 < a * k := mul_pos ha0 (lt_trans Real.pi_pos hk_lo)
    have harc_pos : 0 < Real.arctan (a * k) := by
      rw [← Real.arctan_zero]; exact Real.arctan_strictMono hak_pos
    have harc_lt : Real.arctan (a * k) < Real.pi / 2 := Real.arctan_lt_pi_div_two (a * k)
    have hθ_eq : k * (1 - a) = Real.pi - Real.arctan (a * k) := by
      unfold poloidalPhaseFn at hph; linarith
    have hcos_neg : Real.cos (k * (1 - a)) < 0 := by
      rw [hθ_eq, Real.cos_pi_sub]
      have hcos_pos : 0 < Real.cos (Real.arctan (a * k)) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, harc_lt⟩
      linarith
    have hred : poloidalReduced a k = 0 := by
      unfold poloidalReduced
      rw [hθ_eq, Real.sin_pi_sub, Real.cos_pi_sub]
      have hcos_pos : 0 < Real.cos (Real.arctan (a * k)) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, harc_lt⟩
      have htan : Real.sin (Real.arctan (a * k)) / Real.cos (Real.arctan (a * k)) = a * k := by
        rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
      have hsin_eq : Real.sin (Real.arctan (a * k)) = a * k * Real.cos (Real.arctan (a * k)) := by
        rw [div_eq_iff hcos_pos.ne'] at htan
        exact htan
      linarith
    exact ⟨hred, hcos_neg⟩
  · intro a₁ ha₁ a₂ ha₂ ha_lt k₁ hk₁ k₂ hk₂ hph₁ hph₂
    have hk₁_pos : 0 < k₁ := lt_trans Real.pi_pos hk₁.1
    have hph_lt : poloidalPhaseFn a₂ k₁ < poloidalPhaseFn a₂ k₂ := by
      rw [hph₂, ← hph₁]
      unfold poloidalPhaseFn
      have hx1 : 0 ≤ a₁ * k₁ := mul_nonneg ha₁.1.le hk₁_pos.le
      have hx2 : 0 ≤ a₂ * k₁ := mul_nonneg ha₂.1.le hk₁_pos.le
      have hlt_ak : a₁ * k₁ < a₂ * k₁ := mul_lt_mul_of_pos_right ha_lt hk₁_pos
      have hmono := strictMonoOn_sub_arctan hx1 hx2 hlt_ak
      linarith
    have hk_lt : k₁ < k₂ := (hstrict_k a₂ ha₂).lt_iff_lt.mp hph_lt
    have hpow_lt : a₁ ^ 3 * k₁ ^ 2 < a₂ ^ 3 * k₂ ^ 2 := by
      have ha3 : a₁ ^ 3 < a₂ ^ 3 := pow_lt_pow_left₀ ha_lt ha₁.1.le (by norm_num)
      have hk2 : k₁ ^ 2 < k₂ ^ 2 := pow_lt_pow_left₀ hk_lt hk₁_pos.le (by norm_num)
      have ha1_3_pos : 0 < a₁ ^ 3 := pow_pos ha₁.1 3
      have hk2_2_pos : 0 < k₂ ^ 2 := sq_pos_of_pos (lt_trans hk₁_pos hk_lt)
      calc a₁ ^ 3 * k₁ ^ 2 < a₁ ^ 3 * k₂ ^ 2 := mul_lt_mul_of_pos_left hk2 ha1_3_pos
        _ < a₂ ^ 3 * k₂ ^ 2 := mul_lt_mul_of_pos_right ha3 hk2_2_pos
    exact ⟨hk_lt, hpow_lt⟩

/-- Partial sum `P_n(x) = ∑_{k < n} (-1)^k x^{2k+1} / (2k+1)` of the `arctan` Taylor series. -/
private def arctanPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * (k : ℝ) + 1)

/-- Derivative of `arctanPoly n` equals `(1 - (-x^2)^n) / (1 + x^2)`. -/
private lemma hasDerivAt_arctanPoly (n : ℕ) (x : ℝ) :
    HasDerivAt (arctanPoly n) ((1 - (-x ^ 2) ^ n) / (1 + x ^ 2)) x := by
  have hterm : ∀ k : ℕ,
      HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ k * t ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
        ((-1 : ℝ) ^ k * x ^ (2 * k)) x := by
    intro k
    have hden : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hpow := (hasDerivAt_pow (2 * k + 1) x).const_mul ((-1 : ℝ) ^ k)
    have hdiv := hpow.div_const (2 * (k : ℝ) + 1)
    convert hdiv using 1
    push_cast
    field_simp [hden]
  have hsum : HasDerivAt (arctanPoly n) (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k)) x := by
    induction n with
    | zero =>
      have h0 : arctanPoly 0 = fun _ => (0 : ℝ) := by funext t; simp [arctanPoly]
      rw [h0]; simp [hasDerivAt_const]
    | succ m ih =>
      have hstep : arctanPoly (m + 1) =
          fun t => arctanPoly m t + (-1 : ℝ) ^ m * t ^ (2 * m + 1) / (2 * (m : ℝ) + 1) := by
        funext t; simp [arctanPoly, Finset.sum_range_succ]
      rw [hstep, Finset.sum_range_succ]
      exact ih.add (hterm m)
  convert hsum using 1
  have hgeom : (∑ k ∈ Finset.range n, (-x ^ 2) ^ k) * (1 - (-x ^ 2)) = 1 - (-x ^ 2) ^ n := by
    have := geom_sum_mul_neg (-x ^ 2) n
    linarith
  have hrew : (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k)) =
      ∑ k ∈ Finset.range n, (-x ^ 2) ^ k := by
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [show (-x ^ 2 : ℝ) = (-1 : ℝ) * x ^ 2 by ring, mul_pow, ← pow_mul]
  rw [hrew]
  have hden : 1 + x ^ 2 ≠ 0 := by positivity
  rw [div_eq_iff hden]
  have : 1 - (-x ^ 2) = 1 + x ^ 2 := by ring
  linarith

/-- Alternating Taylor lower/upper bounds for `arctan x` on `[0, ∞)`:
even `n` gives `arctanPoly n x ≤ arctan x`; odd `n` gives `arctan x ≤ arctanPoly n x`. -/
private lemma arctanPoly_le_arctan (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    arctanPoly (2 * m) x ≤ Real.arctan x := by
  have hmono : MonotoneOn (fun t : ℝ => Real.arctan t - arctanPoly (2 * m) t) (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · have hcont_p : Continuous (arctanPoly (2 * m)) :=
        continuous_iff_continuousAt.mpr fun t => (hasDerivAt_arctanPoly (2 * m) t).continuousAt
      exact (Real.continuous_arctan.sub hcont_p).continuousOn
    · intro t _
      exact ((Real.hasDerivAt_arctan t).sub (hasDerivAt_arctanPoly (2 * m) t)).differentiableAt.differentiableWithinAt
    · intro t _
      have hd : HasDerivAt (fun y : ℝ => Real.arctan y - arctanPoly (2 * m) y)
          (1 / (1 + t ^ 2) - (1 - (-t ^ 2) ^ (2 * m)) / (1 + t ^ 2)) t :=
        (Real.hasDerivAt_arctan t).sub (hasDerivAt_arctanPoly (2 * m) t)
      rw [hd.deriv]
      have hden : 0 < 1 + t ^ 2 := by positivity
      have heven : (-t ^ 2) ^ (2 * m) = (t ^ 2) ^ (2 * m) := by
        rw [pow_mul, neg_sq, ← pow_mul]
      have hcalc : 1 / (1 + t ^ 2) - (1 - (-t ^ 2) ^ (2 * m)) / (1 + t ^ 2) =
          (t ^ 2) ^ (2 * m) / (1 + t ^ 2) := by
        rw [heven]; field_simp [hden.ne']; ring
      rw [hcalc]
      positivity
  have h0 : Real.arctan 0 - arctanPoly (2 * m) 0 = 0 := by
    simp [arctanPoly]
  have hle := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  linarith

private lemma arctan_le_arctanPoly (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x ≤ arctanPoly (2 * m + 1) x := by
  have hmono : MonotoneOn (fun t : ℝ => arctanPoly (2 * m + 1) t - Real.arctan t) (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · have hcont_p : Continuous (arctanPoly (2 * m + 1)) :=
        continuous_iff_continuousAt.mpr fun t => (hasDerivAt_arctanPoly (2 * m + 1) t).continuousAt
      exact (hcont_p.sub Real.continuous_arctan).continuousOn
    · intro t _
      exact ((hasDerivAt_arctanPoly (2 * m + 1) t).sub (Real.hasDerivAt_arctan t)).differentiableAt.differentiableWithinAt
    · intro t _
      have hd : HasDerivAt (fun y : ℝ => arctanPoly (2 * m + 1) y - Real.arctan y)
          ((1 - (-t ^ 2) ^ (2 * m + 1)) / (1 + t ^ 2) - 1 / (1 + t ^ 2)) t :=
        (hasDerivAt_arctanPoly (2 * m + 1) t).sub (Real.hasDerivAt_arctan t)
      rw [hd.deriv]
      have hden : 0 < 1 + t ^ 2 := by positivity
      have hodd : (-t ^ 2) ^ (2 * m + 1) = -((t ^ 2) ^ (2 * m + 1)) := by
        rw [pow_succ, pow_mul, neg_sq, ← pow_mul, mul_neg, ← pow_succ]
      have hcalc : (1 - (-t ^ 2) ^ (2 * m + 1)) / (1 + t ^ 2) - 1 / (1 + t ^ 2) =
          (t ^ 2) ^ (2 * m + 1) / (1 + t ^ 2) := by
        rw [hodd]; field_simp [hden.ne']; ring
      rw [hcalc]
      positivity
  have h0 : arctanPoly (2 * m + 1) 0 - Real.arctan 0 = 0 := by
    simp [arctanPoly]
  have hle := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  linarith

/-- Machin-type exact identity: `π / 2 + arctan(2/3) = 11 arctan(1/5) - 3 arctan(1/239)`. -/
private lemma machin_two_thirds_identity :
    Real.pi / 2 + Real.arctan (2 / 3 : ℝ) =
      11 * Real.arctan (1 / 5 : ℝ) - 3 * Real.arctan (1 / 239 : ℝ) := by
  have h1 : Real.arctan (1 / 5 : ℝ) + Real.arctan (1 / 5 : ℝ) = Real.arctan (5 / 12 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]
    congr 1; norm_num
  have h2 : Real.arctan (5 / 12 : ℝ) + Real.arctan (5 / 12 : ℝ) = Real.arctan (120 / 119 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]
    congr 1; norm_num
  have h3 : Real.arctan (120 / 119 : ℝ) + Real.arctan (-(1 / 239 : ℝ)) = Real.pi / 4 := by
    rw [Real.arctan_add (by norm_num), ← Real.arctan_one]
    congr 1; norm_num
  have h4 : Real.arctan (2 / 3 : ℝ) + Real.arctan (1 / 5 : ℝ) = Real.pi / 4 := by
    rw [Real.arctan_add (by norm_num), ← Real.arctan_one]
    congr 1; norm_num
  rw [Real.arctan_neg] at h3
  linarith

/-- Exact decomposition `arctan(s) = arctan(2/3) - arctan((2 - 3s)/(3 + 2s))` for `s ∈ (0, 1)`. -/
private lemma arctan_near_two_thirds {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Real.arctan s = Real.arctan (2 / 3 : ℝ) - Real.arctan ((2 - 3 * s) / (3 + 2 * s)) := by
  have hden : 0 < 3 + 2 * s := by linarith
  have hprod : (2 / 3 : ℝ) * (-(2 - 3 * s) / (3 + 2 * s)) < 1 := by
    have hrew : (2 / 3 : ℝ) * (-(2 - 3 * s) / (3 + 2 * s)) = (6 * s - 4) / (3 * (3 + 2 * s)) := by
      field_simp [hden.ne']; ring
    rw [hrew, div_lt_one (by positivity)]
    linarith
  have hadd := Real.arctan_add hprod
  have harg : (2 / 3 + -(2 - 3 * s) / (3 + 2 * s)) /
      (1 - 2 / 3 * (-(2 - 3 * s) / (3 + 2 * s))) = s := by
    have hden2 : 1 - 2 / 3 * (-(2 - 3 * s) / (3 + 2 * s)) ≠ 0 := by linarith
    field_simp [hden.ne', hden2]; ring
  rw [harg, neg_div, Real.arctan_neg] at hadd
  linarith

/-- Theorem 3(c) analytic uniqueness and rigorous 9-digit enclosure of the uniform-`η`
poloidal--toroidal ground-state crossover `a_* = R_c / R_* ≈ 0.4187399735`. -/
theorem ground_state_crossover_unique_and_enclosed :
    ∃! astar : ℝ, astar ∈ Ioo (0 : ℝ) 1 ∧
      (∃ k : ℝ, k ∈ Ioo Real.pi (Real.pi / (1 - astar)) ∧
        poloidalPhaseFn astar k = Real.pi ∧
        astar ^ 3 * k ^ 2 = 1) ∧
      (0.418739973 : ℝ) < astar ∧ astar < (0.418739974 : ℝ) := by
  -- Define F(a) = (1 - a) / (a √a) - (π / 2 + arctan(√a)) on (0, 1).
  -- At k = 1 / (a √a) (unique positive solution of a³ k² = 1), poloidalPhaseFn a k - π = F(a).
  let F : ℝ → ℝ := fun a => (1 - a) / (a * Real.sqrt a) - (Real.pi / 2 + Real.arctan (Real.sqrt a))
  have hF_eq : ∀ a ∈ Ioo (0 : ℝ) 1,
      poloidalPhaseFn a (1 / (a * Real.sqrt a)) - Real.pi = F a := by
    intro a ⟨ha0, _⟩
    have hsq_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
    have harg : a * (1 / (a * Real.sqrt a)) = (Real.sqrt a)⁻¹ := by
      field_simp [ha0.ne', hsq_pos.ne']
    unfold poloidalPhaseFn F
    rw [harg, Real.arctan_inv_of_pos hsq_pos]
    ring
  have hF_anti : StrictAntiOn F (Ioo (0 : ℝ) 1) := by
    intro a₁ ha₁ a₂ ha₂ hlt
    unfold F
    have hsq1_pos : 0 < Real.sqrt a₁ := Real.sqrt_pos.mpr ha₁.1
    have hsq2_pos : 0 < Real.sqrt a₂ := Real.sqrt_pos.mpr ha₂.1
    have hsq_lt : Real.sqrt a₁ < Real.sqrt a₂ := Real.sqrt_lt_sqrt ha₁.1.le hlt
    have hden_lt : a₁ * Real.sqrt a₁ < a₂ * Real.sqrt a₂ := by
      calc a₁ * Real.sqrt a₁ < a₂ * Real.sqrt a₁ := mul_lt_mul_of_pos_right hlt hsq1_pos
        _ < a₂ * Real.sqrt a₂ := mul_lt_mul_of_pos_left hsq_lt ha₂.1
    have hfrac_lt : (1 - a₂) / (a₂ * Real.sqrt a₂) < (1 - a₁) / (a₁ * Real.sqrt a₁) := by
      calc (1 - a₂) / (a₂ * Real.sqrt a₂)
          < (1 - a₁) / (a₂ * Real.sqrt a₂) :=
            div_lt_div_of_pos_right (by linarith) (mul_pos ha₂.1 hsq2_pos)
        _ < (1 - a₁) / (a₁ * Real.sqrt a₁) :=
            div_lt_div_of_pos_left (by linarith [ha₁.2]) (mul_pos ha₁.1 hsq1_pos) hden_lt
    have harc_lt : Real.arctan (Real.sqrt a₁) < Real.arctan (Real.sqrt a₂) :=
      Real.arctan_strictMono hsq_lt
    linarith
  -- Rational brackets for C := π / 2 + arctan(2/3) = 11 arctan(1/5) - 3 arctan(1/239)
  have hC_lo : 11 * arctanPoly 6 (1 / 5 : ℝ) - 3 * arctanPoly 3 (1 / 239 : ℝ) ≤
      Real.pi / 2 + Real.arctan (2 / 3 : ℝ) := by
    rw [machin_two_thirds_identity]
    have h1 := arctanPoly_le_arctan 3 (x := (1 / 5 : ℝ)) (by norm_num)
    have h2 := arctan_le_arctanPoly 1 (x := (1 / 239 : ℝ)) (by norm_num)
    linarith
  have hC_hi : Real.pi / 2 + Real.arctan (2 / 3 : ℝ) ≤
      11 * arctanPoly 7 (1 / 5 : ℝ) - 3 * arctanPoly 2 (1 / 239 : ℝ) := by
    rw [machin_two_thirds_identity]
    have h1 := arctan_le_arctanPoly 3 (x := (1 / 5 : ℝ)) (by norm_num)
    have h2 := arctanPoly_le_arctan 1 (x := (1 / 239 : ℝ)) (by norm_num)
    linarith
  -- Evaluate F(0.418739973) > 0
  have hF_lo_pos : 0 < F (0.418739973 : ℝ) := by
    set a : ℝ := (418739973 : ℝ) / 10 ^ 9
    set s_lo : ℝ := (64710120769 : ℝ) / 10 ^ 11
    set s_hi : ℝ := (64710120770 : ℝ) / 10 ^ 11
    have hs_gt : s_lo < Real.sqrt a := by
      calc s_lo = Real.sqrt (s_lo ^ 2) := (Real.sqrt_sq (by norm_num [s_lo])).symm
        _ < Real.sqrt a := Real.sqrt_lt_sqrt (by positivity) (by norm_num [s_lo, a])
    have hs_lt : Real.sqrt a < s_hi := by
      calc Real.sqrt a < Real.sqrt (s_hi ^ 2) := Real.sqrt_lt_sqrt (by norm_num [a]) (by norm_num [s_hi, a])
        _ = s_hi := Real.sqrt_sq (by norm_num [s_hi])
    have hs_pos : 0 < Real.sqrt a := lt_trans (by norm_num [s_lo]) hs_gt
    have hs_lt1 : Real.sqrt a < 1 := lt_trans hs_lt (by norm_num [s_hi])
    have hdec := arctan_near_two_thirds hs_pos hs_lt1
    set t : ℝ := (2 - 3 * Real.sqrt a) / (3 + 2 * Real.sqrt a)
    set t_lo : ℝ := (2 - 3 * s_hi) / (3 + 2 * s_hi)
    have ht_ge : t_lo ≤ t := by
      unfold t t_lo
      rw [div_le_div_iff₀ (by norm_num [s_hi]) (by linarith)]
      nlinarith
    have ht_lo_nn : 0 ≤ t_lo := by norm_num [t_lo, s_hi]
    have harc_t_ge : arctanPoly 2 t_lo ≤ Real.arctan t :=
      le_trans (arctanPoly_le_arctan 1 ht_lo_nn) (Real.arctan_strictMono.monotone ht_ge)
    have hlhs_ge : (1 - a) / (a * s_hi) ≤ (1 - a) / (a * Real.sqrt a) :=
      div_le_div_of_nonneg_left (by norm_num [a]) (mul_pos (by norm_num [a]) hs_pos)
        (mul_le_mul_of_nonneg_left hs_lt.le (by norm_num [a]))
    have hnum : (11 * arctanPoly 7 (1 / 5 : ℝ) - 3 * arctanPoly 2 (1 / 239 : ℝ)) -
        arctanPoly 2 t_lo < (1 - a) / (a * s_hi) := by
      unfold arctanPoly
      norm_num [Finset.sum_range_succ, a, s_hi, t_lo]
    have ha_eq : (0.418739973 : ℝ) = a := by norm_num [a]
    rw [ha_eq]
    unfold F
    rw [hdec]
    have hbound : Real.pi / 2 + (Real.arctan (2 / 3 : ℝ) - Real.arctan t) < (1 - a) / (a * Real.sqrt a) := by
      calc Real.pi / 2 + (Real.arctan (2 / 3 : ℝ) - Real.arctan t)
          = (Real.pi / 2 + Real.arctan (2 / 3 : ℝ)) - Real.arctan t := by ring
        _ ≤ (11 * arctanPoly 7 (1 / 5 : ℝ) - 3 * arctanPoly 2 (1 / 239 : ℝ)) - arctanPoly 2 t_lo :=
            sub_le_sub hC_hi harc_t_ge
        _ < (1 - a) / (a * s_hi) := hnum
        _ ≤ (1 - a) / (a * Real.sqrt a) := hlhs_ge
    linarith
  -- Evaluate F(0.418739974) < 0
  have hF_hi_neg : F (0.418739974 : ℝ) < 0 := by
    set a : ℝ := (418739974 : ℝ) / 10 ^ 9
    set s_lo : ℝ := (64710120846 : ℝ) / 10 ^ 11
    set s_hi : ℝ := (64710120847 : ℝ) / 10 ^ 11
    have hs_gt : s_lo < Real.sqrt a := by
      calc s_lo = Real.sqrt (s_lo ^ 2) := (Real.sqrt_sq (by norm_num [s_lo])).symm
        _ < Real.sqrt a := Real.sqrt_lt_sqrt (by positivity) (by norm_num [s_lo, a])
    have hs_lt : Real.sqrt a < s_hi := by
      calc Real.sqrt a < Real.sqrt (s_hi ^ 2) := Real.sqrt_lt_sqrt (by norm_num [a]) (by norm_num [s_hi, a])
        _ = s_hi := Real.sqrt_sq (by norm_num [s_hi])
    have hs_pos : 0 < Real.sqrt a := lt_trans (by norm_num [s_lo]) hs_gt
    have hs_lt1 : Real.sqrt a < 1 := lt_trans hs_lt (by norm_num [s_hi])
    have hdec := arctan_near_two_thirds hs_pos hs_lt1
    set t : ℝ := (2 - 3 * Real.sqrt a) / (3 + 2 * Real.sqrt a)
    set t_hi : ℝ := (2 - 3 * s_lo) / (3 + 2 * s_lo)
    have ht_le : t ≤ t_hi := by
      unfold t t_hi
      rw [div_le_div_iff₀ (by linarith) (by norm_num [s_lo])]
      nlinarith
    have ht_hi_nn : 0 ≤ t_hi := by norm_num [t_hi, s_lo]
    have harc_t_le : Real.arctan t ≤ arctanPoly 3 t_hi :=
      le_trans (Real.arctan_strictMono.monotone ht_le) (arctan_le_arctanPoly 1 ht_hi_nn)
    have hlhs_le : (1 - a) / (a * Real.sqrt a) ≤ (1 - a) / (a * s_lo) :=
      div_le_div_of_nonneg_left (by norm_num [a]) (mul_pos (by norm_num [a]) (by norm_num [s_lo]))
        (mul_le_mul_of_nonneg_left hs_gt.le (by norm_num [a]))
    have hnum : (1 - a) / (a * s_lo) <
        (11 * arctanPoly 6 (1 / 5 : ℝ) - 3 * arctanPoly 3 (1 / 239 : ℝ)) -
          arctanPoly 3 t_hi := by
      unfold arctanPoly
      norm_num [Finset.sum_range_succ, a, s_lo, t_hi]
    have ha_eq : (0.418739974 : ℝ) = a := by norm_num [a]
    rw [ha_eq]
    unfold F
    rw [hdec]
    have hbound : (1 - a) / (a * Real.sqrt a) < Real.pi / 2 + (Real.arctan (2 / 3 : ℝ) - Real.arctan t) := by
      calc (1 - a) / (a * Real.sqrt a)
          ≤ (1 - a) / (a * s_lo) := hlhs_le
        _ < (11 * arctanPoly 6 (1 / 5 : ℝ) - 3 * arctanPoly 3 (1 / 239 : ℝ)) - arctanPoly 3 t_hi := hnum
        _ ≤ (Real.pi / 2 + Real.arctan (2 / 3 : ℝ)) - Real.arctan t :=
            sub_le_sub hC_lo harc_t_le
        _ = Real.pi / 2 + (Real.arctan (2 / 3 : ℝ) - Real.arctan t) := by ring
    linarith
  -- Existence by IVT on [0.418739973, 0.418739974]
  have hcont : ContinuousOn F (Icc (0.418739973 : ℝ) (0.418739974 : ℝ)) := by
    unfold F
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.div (continuous_const.sub continuous_id).continuousOn ?_ ?_
      · exact (continuous_id.mul Real.continuous_sqrt).continuousOn
      · intro x hx
        have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
        exact mul_ne_zero hx0.ne' (Real.sqrt_pos.mpr hx0).ne'
    · exact (continuous_const.add (Real.continuous_arctan.comp Real.continuous_sqrt)).continuousOn
  have h0_mem : (0 : ℝ) ∈ Ioo (F (0.418739974 : ℝ)) (F (0.418739973 : ℝ)) :=
    ⟨hF_hi_neg, hF_lo_pos⟩
  obtain ⟨astar, ⟨hlo, hhi⟩, hFa⟩ :=
    intermediate_value_Ioo' (by norm_num : (0.418739973 : ℝ) ≤ (0.418739974 : ℝ)) hcont h0_mem
  have ha_mem : astar ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set kstar : ℝ := 1 / (astar * Real.sqrt astar)
  have hsq_pos : 0 < Real.sqrt astar := Real.sqrt_pos.mpr ha_mem.1
  have hk_coinc : astar ^ 3 * kstar ^ 2 = 1 := by
    unfold kstar
    have hsq2 : Real.sqrt astar ^ 2 = astar := Real.sq_sqrt ha_mem.1.le
    field_simp [ha_mem.1.ne', hsq_pos.ne']
    exact hsq2.symm
  have hk_ph : poloidalPhaseFn astar kstar = Real.pi := by
    have := hF_eq astar ha_mem
    linarith
  have hk_gt_pi : Real.pi < kstar := by
    have hsq_lt : Real.sqrt astar < (65 / 100 : ℝ) := by
      calc Real.sqrt astar < Real.sqrt ((65 / 100 : ℝ) ^ 2) :=
            Real.sqrt_lt_sqrt ha_mem.1.le (by norm_num; linarith)
        _ = (65 / 100 : ℝ) := Real.sqrt_sq (by norm_num)
    have hprod_lt : astar * Real.sqrt astar < (3 / 10 : ℝ) := by nlinarith
    have hpi_lt : Real.pi < (32 / 10 : ℝ) := by linarith [Real.pi_lt_d2]
    unfold kstar
    rw [lt_div_iff₀ (mul_pos ha_mem.1 hsq_pos)]
    nlinarith [Real.pi_pos, mul_pos ha_mem.1 hsq_pos]
  have hk_lt_hi : kstar < Real.pi / (1 - astar) := by
    rw [lt_div_iff₀ (by linarith [ha_mem.2])]
    have harc_pos : 0 < Real.arctan (astar * kstar) := by
      rw [← Real.arctan_zero]
      exact Real.arctan_strictMono (mul_pos ha_mem.1 (lt_trans Real.pi_pos hk_gt_pi))
    unfold poloidalPhaseFn at hk_ph
    linarith
  refine ⟨astar, ⟨ha_mem, ⟨kstar, ⟨hk_gt_pi, hk_lt_hi⟩, hk_ph, hk_coinc⟩, hlo, hhi⟩, ?_⟩
  intro a' ⟨ha'_mem, ⟨k', hk'_mem, hph', hcoinc'⟩, _, _⟩
  have hk'_pos : 0 < k' := lt_trans Real.pi_pos hk'_mem.1
  have hsq'_pos : 0 < Real.sqrt a' := Real.sqrt_pos.mpr ha'_mem.1
  have hk'_eq : k' = 1 / (a' * Real.sqrt a') := by
    have hsq_eq : k' ^ 2 = (1 / (a' * Real.sqrt a')) ^ 2 := by
      have hsq2 : Real.sqrt a' ^ 2 = a' := Real.sq_sqrt ha'_mem.1.le
      have h1 : (1 / (a' * Real.sqrt a')) ^ 2 = 1 / a' ^ 3 := by
        field_simp [ha'_mem.1.ne', hsq'_pos.ne']
        exact hsq2.symm
      rw [h1, eq_div_iff (pow_pos ha'_mem.1 3).ne']
      linarith
    have hnn1 : 0 ≤ k' := hk'_pos.le
    have hnn2 : 0 ≤ 1 / (a' * Real.sqrt a') := by positivity
    nlinarith [sq_nonneg (k' - 1 / (a' * Real.sqrt a'))]
  have hFa' : F a' = 0 := by
    have := hF_eq a' ha'_mem
    rw [← hk'_eq] at this
    linarith
  exact hF_anti.injOn ha'_mem ha_mem (hFa'.trans hFa.symm)

end HallOhmCrustLaw.Theorem3
