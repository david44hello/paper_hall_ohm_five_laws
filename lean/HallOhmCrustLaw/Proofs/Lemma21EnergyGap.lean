-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HallOhmCrustLaw.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Topology.Algebra.InfiniteSum.Order

@[expose] public section

/-!
# Lemma 2.1: Exact Energy Balance, Mie-Mode Poincaré Inequality, Compactness Tail, and Spectral Gap
-/

noncomputable section

namespace HallOhmCrustLaw.Lemma21

open MeasureTheory Set

/-- Pointwise Hall orthogonality: `χ (J × B) · J = 0` everywhere in `ℝ³` (Lemma 2.1, step 4). -/
theorem hall_orthogonality (χ : ℝ) (J B : Vec3) :
    dotProduct (hallElectric χ J B) J = 0 := by
  simp [hallElectric, dotProduct, crossProduct, Fin.sum_univ_three]
  ring

/-- Differential Grönwall exponential decay: if `E'(t) ≤ -2 λ₁ E(t)` on `(0, T)` with `E`
continuous on `[0, T]`, then `E(t) ≤ E(0) e^{-2 λ₁ t}` for all `t ∈ [0, T]` (Eq. 2.6). -/
theorem energy_decay_gronwall {T lam1 : ℝ} {E E' : ℝ → ℝ}
    (hT : 0 ≤ T)
    (hE_cont : ContinuousOn E (Icc 0 T))
    (hE_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt E (E' t) t)
    (hdecay : ∀ t ∈ Ioo 0 T, E' t ≤ -2 * lam1 * E t) :
    ∀ t ∈ Icc 0 T, E t ≤ E 0 * Real.exp (-2 * lam1 * t) := by
  intro t ht
  let F : ℝ → ℝ := fun s => Real.exp (2 * lam1 * s) * E s
  have hF_cont : ContinuousOn F (Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hE_cont
  have hF_deriv : ∀ s ∈ Ioo 0 T,
      HasDerivAt F (Real.exp (2 * lam1 * s) * (E' s + 2 * lam1 * E s)) s := by
    intro s hs
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (2 * lam1 * x))
        (Real.exp (2 * lam1 * s) * (2 * lam1)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (2 * lam1)).exp
    have h2 := h1.mul (hE_deriv s hs)
    convert h2 using 1
    ring
  have hF_anti : AntitoneOn F (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hF_cont
    · intro s hs
      rw [interior_Icc] at hs
      exact (hF_deriv s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hF_deriv s hs).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hdecay s hs])
  have hFt : F t ≤ F 0 := hF_anti (left_mem_Icc.mpr hT) ht ht.1
  have hF0 : F 0 = E 0 := by simp [F]
  rw [hF0] at hFt
  have hexp : 0 < Real.exp (2 * lam1 * t) := Real.exp_pos _
  calc E t = Real.exp (-2 * lam1 * t) * (Real.exp (2 * lam1 * t) * E t) := by
        rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    _ ≤ Real.exp (-2 * lam1 * t) * E 0 :=
        mul_le_mul_of_nonneg_left hFt (Real.exp_pos _).le
    _ = E 0 * Real.exp (-2 * lam1 * t) := mul_comm _ _

private lemma interval_integrable_of_continuousOn {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact hf

private lemma radial_weight_continuousOn {a b : ℝ} (ha : 0 < a) (c : ℝ) :
    ContinuousOn (fun r : ℝ => c / r ^ 2) (Icc a b) := by
  have hs : ContinuousOn (fun r : ℝ => r ^ 2) (Icc a b) :=
    continuousOn_id.pow 2
  refine continuousOn_const.div hs ?_
  intro r hr
  exact pow_ne_zero 2 (ha.trans_le hr.1).ne'

private lemma integral_square_nonneg {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    0 ≤ ∫ r in a..b, (f r) ^ 2 := by
  apply intervalIntegral.integral_nonneg hab
  intro r _
  exact sq_nonneg (f r)

/-- Radial integration by parts for the poloidal Mie operator `L_ℓ u = -u'' + ℓ(ℓ+1) r⁻² u`
under Meissner inner boundary condition `u(R_c) = 0` and vacuum outer Robin condition
`u'(R_*) + (ℓ / R_*) u(R_*) = 0` (Lemma 2.1, step 5). -/
theorem mie_radial_ibp {ℓ : ℕ} {Rc Rstar : ℝ} {u u' u'' : ℝ → ℝ}
    (hRc : 0 < Rc) (hRcR : Rc < Rstar)
    (hu : ∀ r ∈ Icc Rc Rstar, HasDerivAt u (u' r) r)
    (hu' : ∀ r ∈ Icc Rc Rstar, HasDerivAt u' (u'' r) r)
    (hu'_cont : ContinuousOn u' (Icc Rc Rstar))
    (hu''_cont : ContinuousOn u'' (Icc Rc Rstar))
    (h_in : u Rc = 0)
    (h_robin : u' Rstar + ((ℓ : ℝ) / Rstar) * u Rstar = 0) :
    (∫ r in Rc..Rstar, u r * mieRadialOp ℓ u u'' r) =
      (∫ r in Rc..Rstar, ((u' r) ^ 2 + ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2) * (u r) ^ 2)) +
        ((ℓ : ℝ) / Rstar) * (u Rstar) ^ 2 := by
  have hu_cont : ContinuousOn u (Icc Rc Rstar) := by
    intro r hr
    exact (hu r hr).continuousAt.continuousWithinAt
  let c : ℝ := (ℓ : ℝ) * ((ℓ : ℝ) + 1)
  let D : ℝ → ℝ := fun r => -(u' r * u' r + u r * u'' r)
  let F : ℝ → ℝ := fun r => (u' r) ^ 2 + (c / r ^ 2) * (u r) ^ 2
  have hD : ContinuousOn D (Icc Rc Rstar) :=
    ((hu'_cont.mul hu'_cont).add (hu_cont.mul hu''_cont)).neg
  have hw : ContinuousOn (fun r : ℝ => c / r ^ 2) (Icc Rc Rstar) :=
    radial_weight_continuousOn hRc c
  have hF : ContinuousOn F (Icc Rc Rstar) :=
    (hu'_cont.pow 2).add (hw.mul (hu_cont.pow 2))
  have hDi : IntervalIntegrable D volume Rc Rstar :=
    interval_integrable_of_continuousOn hRcR.le hD
  have hFi : IntervalIntegrable F volume Rc Rstar :=
    interval_integrable_of_continuousOn hRcR.le hF
  have hftc : (∫ r in Rc..Rstar, D r) =
      -(u Rstar * u' Rstar) - (-(u Rc * u' Rc)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r => -(u r * u' r)) (f' := D) ?_ hDi
    rw [uIcc_of_le hRcR.le]
    intro r hr
    exact ((hu r hr).mul (hu' r hr)).neg
  have hrb : u' Rstar = -(((ℓ : ℝ) / Rstar) * u Rstar) := by
    linarith only [h_robin]
  have hboundary : (∫ r in Rc..Rstar, D r) =
      ((ℓ : ℝ) / Rstar) * (u Rstar) ^ 2 := by
    rw [hftc, h_in, hrb]
    ring
  have heq : (fun r => u r * mieRadialOp ℓ u u'' r) =
      (fun r => F r + D r) := by
    funext r
    dsimp [F, D, c, mieRadialOp]
    ring
  rw [heq, intervalIntegral.integral_add hFi hDi, hboundary]

/-- Elementary Cauchy--Schwarz inequality for continuous real functions on `[a, b]`:
`(∫_a^b f g)² ≤ (∫_a^b f²) (∫_a^b g²)`. -/
theorem intervalIntegral_cauchy_schwarz {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ r in a..b, f r * g r) ^ 2 ≤ (∫ r in a..b, (f r) ^ 2) * (∫ r in a..b, (g r) ^ 2) := by
  let A : ℝ := ∫ r in a..b, (f r) ^ 2
  let B : ℝ := ∫ r in a..b, f r * g r
  let C : ℝ := ∫ r in a..b, (g r) ^ 2
  have hA : 0 ≤ A := integral_square_nonneg hab f
  have hC : 0 ≤ C := integral_square_nonneg hab g
  have hquad (s t : ℝ) : 2 * s * t * B ≤ s ^ 2 * A + t ^ 2 * C := by
    have h₁ : ContinuousOn (fun r => (2 * s * t) * (f r * g r)) (Icc a b) :=
      continuousOn_const.mul (hf.mul hg)
    have h₂ : ContinuousOn (fun r => s ^ 2 * (f r) ^ 2) (Icc a b) :=
      continuousOn_const.mul (hf.pow 2)
    have h₃ : ContinuousOn (fun r => t ^ 2 * (g r) ^ 2) (Icc a b) :=
      continuousOn_const.mul (hg.pow 2)
    have hi₂ := interval_integrable_of_continuousOn hab h₂
    have hi₃ := interval_integrable_of_continuousOn hab h₃
    have hq :
        (∫ r in a..b, (2 * s * t) * (f r * g r)) ≤
        (∫ r in a..b, s ^ 2 * (f r) ^ 2 + t ^ 2 * (g r) ^ 2) := by
      refine intervalIntegral.integral_mono_on hab
        (interval_integrable_of_continuousOn hab h₁)
        (interval_integrable_of_continuousOn hab (h₂.add h₃)) ?_
      intro r _
      nlinarith only [sq_nonneg (s * f r - t * g r)]
    rw [intervalIntegral.integral_add hi₂ hi₃] at hq
    simp only [intervalIntegral.integral_const_mul] at hq
    exact hq
  change B ^ 2 ≤ A * C
  rcases hA.eq_or_lt with hA0 | hApos
  · have hq := hquad (C + 1) B
    rw [← hA0] at hq ⊢
    have ht : 0 < C + 2 := by linarith only [hC]
    apply le_of_mul_le_mul_left _ ht
    nlinarith only [hq]
  · have hq := hquad B A
    apply le_of_mul_le_mul_left _ hApos
    nlinarith only [hq]

private lemma mode_coefficient_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    0 < (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by
  have hl : 0 < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  exact mul_pos hl (by positivity)

private lemma radial_integral_bound {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    {v w : ℝ → ℝ}
    (hv : ContinuousOn v (Icc a b))
    (hw : ContinuousOn w (Icc a b)) :
    (∫ r in a..b, (v r) ^ 2) ≤
      (b ^ 2 / c) * (∫ r in a..b, (w r) ^ 2 + (c / r ^ 2) * (v r) ^ 2) := by
  have hb : 0 < b := ha.trans hab
  have hk : 0 < b ^ 2 / c := div_pos (pow_pos hb 2) hc
  have hweight : ContinuousOn (fun r : ℝ => c / r ^ 2) (Icc a b) :=
    radial_weight_continuousOn ha c
  have hF : ContinuousOn
      (fun r => (w r) ^ 2 + (c / r ^ 2) * (v r) ^ 2) (Icc a b) :=
    (hw.pow 2).add (hweight.mul (hv.pow 2))
  have hG : ContinuousOn
      (fun r => (b ^ 2 / c) * ((w r) ^ 2 + (c / r ^ 2) * (v r) ^ 2)) (Icc a b) :=
    continuousOn_const.mul hF
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab.le
    (interval_integrable_of_continuousOn hab.le (hv.pow 2))
    (interval_integrable_of_continuousOn hab.le hG) ?_
  intro r hr
  have hr0 : 0 < r := ha.trans_le hr.1
  have hrsq : r ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hr0.le hr.2 2
  have hweight_le : c / b ^ 2 ≤ c / r ^ 2 :=
    div_le_div_of_nonneg_left hc.le (pow_pos hr0 2) hrsq
  calc
    (v r) ^ 2 = (b ^ 2 / c) * ((c / b ^ 2) * (v r) ^ 2) := by
      field_simp
    _ ≤ (b ^ 2 / c) * ((w r) ^ 2 + (c / r ^ 2) * (v r) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hk.le
      exact (mul_le_mul_of_nonneg_right hweight_le (sq_nonneg (v r))).trans
        (le_add_of_nonneg_left (sq_nonneg (w r)))

private lemma scale_mode_bound {c k x y : ℝ} (hc : 0 < c) (h : x ≤ k * y) :
    c * x ≤ k * (c * y) := by
  calc
    c * x ≤ c * (k * y) := mul_le_mul_of_nonneg_left h hc.le
    _ = k * (c * y) := mul_left_comm _ _ _

/-- Elementary toroidal Mie-mode Poincaré inequality:
`2 μ₀ E_{T,ℓm} ≤ (R_*² / (ℓ(ℓ+1))) ‖∇ × B_{T,ℓm}‖²_{L²(Ω)}` for every `ℓ ≥ 1` (Lemma 2.1). -/
theorem toroidal_mode_poincare {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {Rc Rstar : ℝ}
    (hRc : 0 < Rc) (hRcR : Rc < Rstar)
    {v v' : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc Rc Rstar))
    (hv'_cont : ContinuousOn v' (Icc Rc Rstar)) :
    toroidalModeEnergy ℓ Rc Rstar v ≤
      (Rstar ^ 2 / ((ℓ : ℝ) * ((ℓ : ℝ) + 1))) * toroidalModeCurlSq ℓ Rc Rstar v v' := by
  have hc := mode_coefficient_pos hℓ
  unfold toroidalModeEnergy toroidalModeCurlSq
  exact scale_mode_bound hc
    (radial_integral_bound hRc hRcR hc hv_cont hv'_cont)

private lemma poincare_of_cauchy_schwarz {A B C K : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hA : A ≤ K * B) (hCS : B ^ 2 ≤ A * C) :
    B ≤ K * C := by
  rcases le_or_gt B 0 with hB | hB
  · exact hB.trans (mul_nonneg hK hC)
  · apply le_of_mul_le_mul_left _ hB
    calc
      B * B = B ^ 2 := (pow_two B).symm
      _ ≤ A * C := hCS
      _ ≤ (K * B) * C := mul_le_mul_of_nonneg_right hA hC
      _ = B * (K * C) := by ring

/-- Elementary poloidal Mie-mode Poincaré inequality (including exterior vacuum energy):
`2 μ₀ E_{P,ℓm} ≤ (R_*² / (ℓ(ℓ+1))) ‖∇ × B_{P,ℓm}‖²_{L²(Ω)}` for every `ℓ ≥ 1` (Lemma 2.1). -/
theorem poloidal_mode_poincare {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {Rc Rstar : ℝ}
    (hRc : 0 < Rc) (hRcR : Rc < Rstar)
    {u u' u'' : ℝ → ℝ}
    (hu : ∀ r ∈ Icc Rc Rstar, HasDerivAt u (u' r) r)
    (hu' : ∀ r ∈ Icc Rc Rstar, HasDerivAt u' (u'' r) r)
    (hu'_cont : ContinuousOn u' (Icc Rc Rstar))
    (hu''_cont : ContinuousOn u'' (Icc Rc Rstar))
    (h_in : u Rc = 0)
    (h_robin : u' Rstar + ((ℓ : ℝ) / Rstar) * u Rstar = 0) :
    poloidalModeEnergy ℓ Rc Rstar u u' ≤
      (Rstar ^ 2 / ((ℓ : ℝ) * ((ℓ : ℝ) + 1))) * poloidalModeCurlSq ℓ Rc Rstar u u'' := by
  let c : ℝ := (ℓ : ℝ) * ((ℓ : ℝ) + 1)
  let K : ℝ := Rstar ^ 2 / c
  let A : ℝ := ∫ r in Rc..Rstar, (u r) ^ 2
  let B : ℝ := ∫ r in Rc..Rstar, u r * mieRadialOp ℓ u u'' r
  let C : ℝ := ∫ r in Rc..Rstar, (mieRadialOp ℓ u u'' r) ^ 2
  have hc : 0 < c := mode_coefficient_pos hℓ
  have hR : 0 < Rstar := hRc.trans hRcR
  have hK : 0 ≤ K := div_nonneg (sq_nonneg Rstar) hc.le
  have hu_cont : ContinuousOn u (Icc Rc Rstar) := by
    intro r hr
    exact (hu r hr).continuousAt.continuousWithinAt
  have hweight : ContinuousOn (fun r : ℝ => c / r ^ 2) (Icc Rc Rstar) :=
    radial_weight_continuousOn hRc c
  have hL : ContinuousOn (mieRadialOp ℓ u u'') (Icc Rc Rstar) :=
    hu''_cont.neg.add (hweight.mul hu_cont)
  have hibp := mie_radial_ibp (ℓ := ℓ) hRc hRcR hu hu' hu'_cont hu''_cont h_in h_robin
  have hboundary : 0 ≤ ((ℓ : ℝ) / Rstar) * (u Rstar) ^ 2 := by
    positivity
  have hbase :
      (∫ r in Rc..Rstar, (u' r) ^ 2 + (c / r ^ 2) * (u r) ^ 2) ≤ B := by
    dsimp only [B]
    rw [hibp]
    exact le_add_of_nonneg_right hboundary
  have hA : A ≤ K * B := by
    exact (radial_integral_bound hRc hRcR hc hu_cont hu'_cont).trans
      (mul_le_mul_of_nonneg_left hbase hK)
  have hC : 0 ≤ C :=
    integral_square_nonneg hRcR.le (mieRadialOp ℓ u u'')
  have hCS : B ^ 2 ≤ A * C :=
    intervalIntegral_cauchy_schwarz hRcR.le hu_cont hL
  have hB : B ≤ K * C :=
    poincare_of_cauchy_schwarz hK hC hA hCS
  unfold poloidalModeEnergy poloidalModeCurlSq
  rw [← hibp]
  exact scale_mode_bound hc hB

/-- Universal Ohmic spectral-gap lower bound `λ₁ ≥ 2 η_min / (μ₀ R_*²) > 0` from the
summed Mie Poincaré inequality `2 μ₀ E ≤ (R_*² / 2) ‖∇ × B‖²_{L²(Ω)}` (Eq. 2.5). -/
theorem spectral_gap_lower_bound {ηmin μ₀ Rstar E_val Q_val curlSq : ℝ}
    (hη : 0 < ηmin) (hμ : 0 < μ₀) (hR : 0 < Rstar) (hE : 0 < E_val)
    (hpoinc : 2 * μ₀ * E_val ≤ (Rstar ^ 2 / 2) * curlSq)
    (hQ : (ηmin / μ₀ ^ 2) * curlSq ≤ Q_val) :
    0 < spectralGapLower ηmin μ₀ Rstar ∧
    spectralGapLower ηmin μ₀ Rstar ≤ Q_val / (2 * E_val) := by
  unfold spectralGapLower
  constructor
  · positivity
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 2 * ηmin * (2 * E_val) = (2 * ηmin / μ₀) * (2 * μ₀ * E_val) := by
      field_simp
    have h2 : (2 * ηmin / μ₀) * (2 * μ₀ * E_val) ≤ (2 * ηmin / μ₀) * ((Rstar ^ 2 / 2) * curlSq) :=
      mul_le_mul_of_nonneg_left hpoinc (by positivity)
    have h3 : (2 * ηmin / μ₀) * ((Rstar ^ 2 / 2) * curlSq) =
        (μ₀ * Rstar ^ 2) * ((ηmin / μ₀ ^ 2) * curlSq) := by
      field_simp
    have h4 : (μ₀ * Rstar ^ 2) * ((ηmin / μ₀ ^ 2) * curlSq) ≤ (μ₀ * Rstar ^ 2) * Q_val :=
      mul_le_mul_of_nonneg_left hQ (by positivity)
    linarith

/-- Uniform high-degree tail decay `∑_{ℓ > L} 2 μ₀ E_ℓ ≤ R_*² M² / ((L+1)(L+2))` powering
compactness of `𝒱 ↪ ℋ` (Lemma 2.1, step 5). -/
theorem compactness_tail_bound {L : ℕ} {Rstar M : ℝ} {E_ell C_ell : ℕ → ℝ}
    (hR : 0 < Rstar) (hM : 0 ≤ M)
    (hmode : ∀ ℓ, L < ℓ → E_ell ℓ ≤ (Rstar ^ 2 / ((ℓ : ℝ) * ((ℓ : ℝ) + 1))) * C_ell ℓ)
    (hC_nonneg : ∀ ℓ, 0 ≤ C_ell ℓ)
    (hC_sum : Summable C_ell)
    (hE_sum : Summable E_ell)
    (hC_bound : ∑' ℓ, C_ell ℓ ≤ M ^ 2) :
    ∑' k, E_ell (L + 1 + k) ≤ (Rstar ^ 2 / (((L : ℝ) + 1) * ((L : ℝ) + 2))) * M ^ 2 := by
  let K : ℝ := Rstar ^ 2 / (((L : ℝ) + 1) * ((L : ℝ) + 2))
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hinj : Function.Injective (fun k : ℕ => L + 1 + k) := by
    intro i j hij
    exact Nat.add_left_cancel hij
  have hEs : Summable (fun k => E_ell (L + 1 + k)) :=
    hE_sum.comp_injective hinj
  have hCs : Summable (fun k => C_ell (L + 1 + k)) :=
    hC_sum.comp_injective hinj
  have hpoint (k : ℕ) :
      E_ell (L + 1 + k) ≤ K * C_ell (L + 1 + k) := by
    have hl : L < L + 1 + k :=
      (Nat.lt_succ_self L).trans_le (Nat.le_add_right (L + 1) k)
    have h1 : (L : ℝ) + 1 ≤ ((L + 1 + k : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
      exact le_add_of_nonneg_right (Nat.cast_nonneg k)
    have h2 : (L : ℝ) + 2 ≤ ((L + 1 + k : ℕ) : ℝ) + 1 := by
      linarith only [h1]
    have hden : ((L : ℝ) + 1) * ((L : ℝ) + 2) ≤
        ((L + 1 + k : ℕ) : ℝ) * (((L + 1 + k : ℕ) : ℝ) + 1) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have hcoeff :
        Rstar ^ 2 / (((L + 1 + k : ℕ) : ℝ) * (((L + 1 + k : ℕ) : ℝ) + 1)) ≤ K := by
      dsimp only [K]
      exact div_le_div_of_nonneg_left (sq_nonneg Rstar) (by positivity) hden
    exact (hmode (L + 1 + k) hl).trans
      (mul_le_mul_of_nonneg_right hcoeff (hC_nonneg _))
  have hsplit :
      (∑ i ∈ Finset.range (L + 1), C_ell i) +
        (∑' k, C_ell (L + 1 + k)) = ∑' ℓ, C_ell ℓ := by
    simpa only [Nat.add_comm] using hC_sum.sum_add_tsum_nat_add (L + 1)
  have hfin : 0 ≤ ∑ i ∈ Finset.range (L + 1), C_ell i :=
    Finset.sum_nonneg (fun i _ => hC_nonneg i)
  have htail : (∑' k, C_ell (L + 1 + k)) ≤ ∑' ℓ, C_ell ℓ := by
    rw [← hsplit]
    exact le_add_of_nonneg_left hfin
  have hscaled : HasSum (fun k => K * C_ell (L + 1 + k))
      (K * ∑' k, C_ell (L + 1 + k)) :=
    hCs.hasSum.mul_left K
  calc
    (∑' k, E_ell (L + 1 + k)) ≤ ∑' k, K * C_ell (L + 1 + k) :=
      hEs.tsum_le_tsum hpoint hscaled.summable
    _ = K * ∑' k, C_ell (L + 1 + k) := hscaled.tsum_eq
    _ ≤ K * M ^ 2 := mul_le_mul_of_nonneg_left (htail.trans hC_bound) hK

end HallOhmCrustLaw.Lemma21
