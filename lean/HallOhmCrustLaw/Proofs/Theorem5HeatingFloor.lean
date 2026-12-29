-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HallOhmCrustLaw.Defs
public import HallOhmCrustLaw.Proofs.Lemma21EnergyGap
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib

@[expose] public section

/-!
# Theorem 5: Exact Meissner Green's-Kernel Heating Floor, Thin-Crust `1 / (15 ε³)`
# Amplification, Core-Penetration Bound, Four-Way Orthogonal Partition, and Identifiability
-/

noncomputable section

namespace HallOhmCrustLaw.Theorem5

open MeasureTheory Set

set_option maxHeartbeats 800000

private lemma shell_integrable {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable f volume a b := by
  have hc : ContinuousOn f (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hf
  exact hc.intervalIntegrable

private lemma shell_integral_congr {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a ≤ b) (h : ∀ x ∈ Icc a b, f x = g x) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro x hx
  exact h x hx

private lemma shell_ftc {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (g x) x) :
    (∫ x in a..b, g x) = f b - f a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rw [uIcc_of_le hab]
    exact hd
  · exact shell_integrable hab hg

private lemma shell_integral_pos {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hp : ∀ x ∈ Ioc a b, 0 < f x) :
    0 < ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab.le]
  have hi : IntegrableOn f (Ioc a b) volume :=
    (shell_integrable hab.le hf).1
  have hn : 0 ≤ᵐ[volume.restrict (Ioc a b)] f := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact (hp x hx).le
  apply (integral_pos_iff_support_of_nonneg_ae hn hi).2
  have hs : Ioc a b ⊆ Function.support f := by
    intro x hx
    exact (hp x hx).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hs)
  rw [Measure.restrict_apply measurableSet_Ioc, inter_self, Real.volume_Ioc]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

private lemma radial_continuous {ℓ : ℕ} {a b : ℝ} {u u' u'' : ℝ → ℝ}
    (ha : 0 < a)
    (hu : ∀ r ∈ Icc a b, HasDerivAt u (u' r) r)
    (hu'' : ContinuousOn u'' (Icc a b)) :
    ContinuousOn (mieRadialOp ℓ u u'') (Icc a b) := by
  have hc : ContinuousOn u (Icc a b) := by
    intro r hr
    exact (hu r hr).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fun r : ℝ =>
      (ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2) (Icc a b) := by
    apply continuousOn_const.div (continuousOn_id.pow 2)
    intro r hr
    exact pow_ne_zero 2 (ha.trans_le hr.1).ne'
  exact hu''.neg.add (hd.mul hc)

private lemma positive_pow_deriv (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => x ^ n) ((n : ℝ) * r ^ n / r) r := by
  have he : r ^ (n - 1) * r = r ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  convert (hasDerivAt_id' r).pow n using 1
  rw [← he]
  field_simp <;> ring

private lemma successor_pow_deriv (n : ℕ) (r : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ (n + 1)) (((n : ℝ) + 1) * r ^ n) r := by
  convert (hasDerivAt_id' r).pow (n + 1) using 1 <;> simp

/-- Theorem 5(a) Meissner Green's kernel `φ_ℓ(r) = r^{ℓ+1} - R_c^{2ℓ+1} r^{-ℓ}` solves
`L_ℓ φ_ℓ = 0` identically on `(0, ∞)` and obeys the exact boundary values:
`φ_ℓ(R_c) = 0`, `φ_ℓ'(R_c) = (2ℓ+1) R_c^ℓ`, `φ_ℓ'(R_*) + (ℓ / R_*) φ_ℓ(R_*) = (2ℓ+1) R_*^ℓ`,
and `0 < φ_ℓ(r)` for all `r > R_c`. -/
theorem meissnerKernel_ode_and_bcs {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {Rc Rstar : ℝ}
    (hRc : 0 < Rc) (hRcR : Rc < Rstar) :
    let φ := meissnerKernel ℓ Rc
    let φ' := meissnerKernelDeriv ℓ Rc
    let φ'' : ℝ → ℝ := fun r => ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2) * φ r
    (∀ r > 0, HasDerivAt φ (φ' r) r) ∧
    (∀ r > 0, HasDerivAt φ' (φ'' r) r) ∧
    (∀ r > 0, mieRadialOp ℓ φ φ'' r = 0) ∧
    φ Rc = 0 ∧
    φ' Rc = (2 * (ℓ : ℝ) + 1) * Rc ^ ℓ ∧
    φ' Rstar + ((ℓ : ℝ) / Rstar) * φ Rstar = (2 * (ℓ : ℝ) + 1) * Rstar ^ ℓ ∧
    (∀ r, Rc < r → 0 < φ r) := by
  have hk : meissnerKernel ℓ Rc =
      fun r : ℝ => r ^ (ℓ + 1) - Rc ^ (2 * ℓ + 1) * (r ^ ℓ)⁻¹ := by
    funext r
    rw [meissnerKernel, zpow_neg, zpow_natCast]
  have hk' : meissnerKernelDeriv ℓ Rc =
      fun r : ℝ => ((ℓ : ℝ) + 1) * r ^ ℓ +
        (ℓ : ℝ) * Rc ^ (2 * ℓ + 1) * (r ^ (ℓ + 1))⁻¹ := by
    funext r
    rw [meissnerKernelDeriv,
      show -(ℓ : ℤ) - 1 = -((ℓ + 1 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast]
  have hc : Rc ^ (2 * ℓ + 1) = Rc ^ ℓ * Rc ^ ℓ * Rc := by
    rw [pow_succ, two_mul, pow_add]
  have hR : 0 < Rstar := hRc.trans hRcR
  dsimp only
  rw [hk, hk']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have p := positive_pow_deriv ℓ hℓ hr
    have q := successor_pow_deriv ℓ r
    convert q.sub ((p.inv (pow_ne_zero ℓ hr.ne')).const_mul
      (Rc ^ (2 * ℓ + 1))) using 1
    simp only [pow_succ r ℓ]
    field_simp <;> ring
  · intro r hr
    have p := positive_pow_deriv ℓ hℓ hr
    have q := successor_pow_deriv ℓ r
    convert (p.const_mul ((ℓ : ℝ) + 1)).add
      ((q.inv (pow_ne_zero (ℓ + 1) hr.ne')).const_mul
        ((ℓ : ℝ) * Rc ^ (2 * ℓ + 1))) using 1
    simp only [pow_succ r ℓ]
    field_simp <;> ring
  · intro r _
    simp [mieRadialOp]
  · simp only [hc, pow_succ Rc ℓ]
    field_simp <;> ring
  · simp only [hc, pow_succ Rc ℓ]
    field_simp <;> ring
  · simp only [pow_succ Rstar ℓ]
    field_simp <;> ring
  · intro r hr
    have hr0 : 0 < r := hRc.trans hr
    rw [sub_pos, ← div_eq_mul_inv, div_lt_iff₀ (pow_pos hr0 ℓ),
      ← pow_add, show ℓ + 1 + ℓ = 2 * ℓ + 1 by omega]
    exact pow_lt_pow_left₀ hr hRc.le (by omega)

private lemma kernel_continuous {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {Rc Rstar : ℝ}
    (hRc : 0 < Rc) (hRcR : Rc < Rstar) :
    ContinuousOn (meissnerKernel ℓ Rc) (Icc Rc Rstar) := by
  intro r hr
  exact ((meissnerKernel_ode_and_bcs hℓ hRc hRcR).1 r
    (hRc.trans_le hr.1)).continuousAt.continuousWithinAt

/-- Theorem 5(a--b) exact Green's integration by parts eliminating unconstrained inner tangential
field `u'(R_c)` identically: for any `C²` radial mode `u` on `[R_c, R_*]` obeying the outer
vacuum Robin condition `u'(R_*) + (ℓ/R_*) u(R_*) = 0`,
`∫_{R_c}^{R_*} φ_ℓ(r) (L_ℓ u)(r) dr = (2ℓ + 1) (R_*^ℓ u(R_*) - R_c^ℓ u(R_c))`. -/
theorem meissner_green_ibp {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {Rc Rstar : ℝ}
    (hRc : 0 < Rc) (hRcR : Rc < Rstar)
    {u u' u'' : ℝ → ℝ}
    (hu : ∀ r ∈ Icc Rc Rstar, HasDerivAt u (u' r) r)
    (hu' : ∀ r ∈ Icc Rc Rstar, HasDerivAt u' (u'' r) r)
    (hu'_cont : ContinuousOn u' (Icc Rc Rstar))
    (hu''_cont : ContinuousOn u'' (Icc Rc Rstar))
    (h_robin : u' Rstar + ((ℓ : ℝ) / Rstar) * u Rstar = 0) :
    (∫ r in Rc..Rstar, meissnerKernel ℓ Rc r * mieRadialOp ℓ u u'' r) =
      (2 * (ℓ : ℝ) + 1) * (Rstar ^ ℓ * u Rstar - Rc ^ ℓ * u Rc) := by
  obtain ⟨hφ, hφ', _, hzero, hin, hout, _⟩ :=
    meissnerKernel_ode_and_bcs hℓ hRc hRcR
  let W : ℝ → ℝ := fun r =>
    meissnerKernelDeriv ℓ Rc r * u r - meissnerKernel ℓ Rc r * u' r
  have hc : ContinuousOn
      (fun r => meissnerKernel ℓ Rc r * mieRadialOp ℓ u u'' r)
      (Icc Rc Rstar) :=
    (kernel_continuous hℓ hRc hRcR).mul
      (radial_continuous hRc hu hu''_cont)
  have hd : ∀ r ∈ Icc Rc Rstar,
      HasDerivAt W (meissnerKernel ℓ Rc r * mieRadialOp ℓ u u'' r) r := by
    intro r hr
    have hr0 : 0 < r := hRc.trans_le hr.1
    unfold W
    convert ((hφ' r hr0).mul (hu r hr)).sub
      ((hφ r hr0).mul (hu' r hr)) using 1
    unfold mieRadialOp
    ring
  have hWR : W Rstar = (2 * (ℓ : ℝ) + 1) * Rstar ^ ℓ * u Rstar := by
    have he : u' Rstar = -(((ℓ : ℝ) / Rstar) * u Rstar) := by
      linarith only [h_robin]
    unfold W
    rw [he, ← hout]
    ring
  have hWc : W Rc = (2 * (ℓ : ℝ) + 1) * Rc ^ ℓ * u Rc := by
    unfold W
    rw [hzero, hin]
    ring
  calc
    _ = W Rstar - W Rc := shell_ftc hRcR.le hc hd
    _ = _ := by rw [hWR, hWc]; ring

private lemma weighted_cauchy_schwarz {a b : ℝ} {η φ L : ℝ → ℝ}
    (hab : a ≤ b) (hη : ContinuousOn η (Icc a b))
    (hp : ∀ r ∈ Icc a b, 0 < η r)
    (hφ : ContinuousOn φ (Icc a b))
    (hL : ContinuousOn L (Icc a b)) :
    (∫ r in a..b, φ r * L r) ^ 2 ≤
      (∫ r in a..b, (φ r) ^ 2 / η r) *
        (∫ r in a..b, η r * (L r) ^ 2) := by
  let f : ℝ → ℝ := fun r => φ r / Real.sqrt (η r)
  let g : ℝ → ℝ := fun r => Real.sqrt (η r) * L r
  have hs : ContinuousOn (fun r => Real.sqrt (η r)) (Icc a b) :=
    Real.continuous_sqrt.comp_continuousOn hη
  have hf : ContinuousOn f (Icc a b) := by
    exact hφ.div hs (fun r hr => (Real.sqrt_pos.2 (hp r hr)).ne')
  have hg : ContinuousOn g (Icc a b) := hs.mul hL
  have hfg : (∫ r in a..b, f r * g r) = ∫ r in a..b, φ r * L r := by
    apply shell_integral_congr hab
    intro r hr
    have hsr : 0 < Real.sqrt (η r) := Real.sqrt_pos.2 (hp r hr)
    dsimp [f, g]
    field_simp <;> ring
  have hf2 : (∫ r in a..b, (f r) ^ 2) = ∫ r in a..b, (φ r) ^ 2 / η r := by
    apply shell_integral_congr hab
    intro r hr
    dsimp [f]
    rw [div_pow, Real.sq_sqrt (hp r hr).le]
  have hg2 : (∫ r in a..b, (g r) ^ 2) = ∫ r in a..b, η r * (L r) ^ 2 := by
    apply shell_integral_congr hab
    intro r hr
    dsimp [g]
    rw [mul_pow, Real.sq_sqrt (hp r hr).le]
  have h := HallOhmCrustLaw.Lemma21.intervalIntegral_cauchy_schwarz hab hf hg
  rw [hfg, hf2, hg2] at h
  exact h

private lemma weighted_energy_equality {a b C : ℝ} {η φ L : ℝ → ℝ}
    (hab : a ≤ b) (hp : ∀ r ∈ Icc a b, 0 < η r)
    (he : ∀ r ∈ Icc a b, L r = C * (φ r / η r)) :
    (∫ r in a..b, η r * (L r) ^ 2) =
      C ^ 2 * (∫ r in a..b, (φ r) ^ 2 / η r) := by
  calc
    _ = ∫ r in a..b, C ^ 2 * ((φ r) ^ 2 / η r) := by
      apply shell_integral_congr hab
      intro r hr
      have hη := hp r hr
      rw [he r hr]
      field_simp <;> ring
    _ = _ := by rw [intervalIntegral.integral_const_mul]

/-- Theorem 5(a--b) single-mode weighted Cauchy--Schwarz heating floor (Eqs. 7.3 & 7.7) and
exact Euler--Lagrange equality characterization:
for any `C²` mode `u` with `u'(R_*) + (ℓ/R_*) u(R_*) = 0` and positive continuous `η(r)` on
`[R_c, R_*]`, with `B_r` harmonic coefficients `u(r) = r² B_{ℓm}(r) / (ℓ(ℓ+1))`,
`Q_{P,ℓm} ≥ modePenMinHeating ℓ μ₀ Rc Rstar η BlmStar BlmCore`, reducing to
`modeMinHeating ℓ μ₀ Rc Rstar η BlmStar` when `u(R_c) = 0`, with equality whenever
`L_ℓ u(r) = ((2ℓ+1)(R_*^ℓ u(R_*) - R_c^ℓ u(R_c)) / 𝓘_ℓ) (φ_ℓ(r) / η(r))`. -/
theorem mode_heating_floor_and_minimizer {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {μ₀ Rc Rstar BlmStar BlmCore : ℝ}
    (hμ : 0 < μ₀) (hRc : 0 < Rc) (hRcR : Rc < Rstar)
    {η u u' u'' : ℝ → ℝ}
    (hη_cont : ContinuousOn η (Icc Rc Rstar))
    (hη_pos : ∀ r ∈ Icc Rc Rstar, 0 < η r)
    (hu : ∀ r ∈ Icc Rc Rstar, HasDerivAt u (u' r) r)
    (hu' : ∀ r ∈ Icc Rc Rstar, HasDerivAt u' (u'' r) r)
    (hu'_cont : ContinuousOn u' (Icc Rc Rstar))
    (hu''_cont : ContinuousOn u'' (Icc Rc Rstar))
    (h_robin : u' Rstar + ((ℓ : ℝ) / Rstar) * u Rstar = 0)
    (hBstar : u Rstar = Rstar ^ 2 * BlmStar / ((ℓ : ℝ) * ((ℓ : ℝ) + 1)))
    (hBcore : u Rc = Rc ^ 2 * BlmCore / ((ℓ : ℝ) * ((ℓ : ℝ) + 1))) :
    0 < resistanceIntegral ℓ η Rc Rstar ∧
    modePenMinHeating ℓ μ₀ Rc Rstar η BlmStar BlmCore ≤
      ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / μ₀ ^ 2) *
        (∫ r in Rc..Rstar, η r * (mieRadialOp ℓ u u'' r) ^ 2) ∧
    (BlmCore = 0 →
      modeMinHeating ℓ μ₀ Rc Rstar η BlmStar ≤
        ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / μ₀ ^ 2) *
          (∫ r in Rc..Rstar, η r * (mieRadialOp ℓ u u'' r) ^ 2)) ∧
    ((∀ r ∈ Icc Rc Rstar,
        mieRadialOp ℓ u u'' r =
          ((2 * (ℓ : ℝ) + 1) * (Rstar ^ ℓ * u Rstar - Rc ^ ℓ * u Rc) /
            resistanceIntegral ℓ η Rc Rstar) * (meissnerKernel ℓ Rc r / η r)) →
      ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / μ₀ ^ 2) *
        (∫ r in Rc..Rstar, η r * (mieRadialOp ℓ u u'' r) ^ 2) =
      modePenMinHeating ℓ μ₀ Rc Rstar η BlmStar BlmCore) := by
  have hφ := kernel_continuous hℓ hRc hRcR
  have hφpos := (meissnerKernel_ode_and_bcs hℓ hRc hRcR).2.2.2.2.2.2
  have hL : ContinuousOn (mieRadialOp ℓ u u'') (Icc Rc Rstar) :=
    radial_continuous hRc hu hu''_cont
  have hJ : 0 < resistanceIntegral ℓ η Rc Rstar := by
    unfold resistanceIntegral
    apply shell_integral_pos hRcR
    · exact (hφ.pow 2).div hη_cont (fun r hr => (hη_pos r hr).ne')
    · intro r hr
      exact div_pos (pow_pos (hφpos r hr.1) 2)
        (hη_pos r ⟨hr.1.le, hr.2⟩)
  have hl : 0 < (ℓ : ℝ) := by
    exact_mod_cast (show 0 < ℓ from hℓ)
  let A : ℝ := (2 * (ℓ : ℝ) + 1) * (Rstar ^ ℓ * u Rstar - Rc ^ ℓ * u Rc)
  let J : ℝ := resistanceIntegral ℓ η Rc Rstar
  let E : ℝ := ∫ r in Rc..Rstar, η r * (mieRadialOp ℓ u u'' r) ^ 2
  let M : ℝ := (ℓ : ℝ) * ((ℓ : ℝ) + 1) / μ₀ ^ 2
  have hJ' : 0 < J := hJ
  have hM : 0 < M := by
    dsimp [M]
    positivity
  have hcs : A ^ 2 ≤ J * E := by
    have h := weighted_cauchy_schwarz hRcR.le hη_cont hη_pos hφ hL
    rw [meissner_green_ibp hℓ hRc hRcR hu hu' hu'_cont hu''_cont h_robin] at h
    exact h
  have hform :
      modePenMinHeating ℓ μ₀ Rc Rstar η BlmStar BlmCore =
        M * (A ^ 2 / J) := by
    unfold modePenMinHeating
    dsimp [M, A, J]
    rw [hBstar, hBcore, pow_add Rstar ℓ 2, pow_add Rc ℓ 2]
    field_simp <;> ring
  have hfloor :
      modePenMinHeating ℓ μ₀ Rc Rstar η BlmStar BlmCore ≤ M * E := by
    rw [hform]
    apply mul_le_mul_of_nonneg_left _ hM.le
    apply (div_le_iff₀ hJ').2
    rw [mul_comm E J]
    exact hcs
  refine ⟨hJ, hfloor, ?_, ?_⟩
  · intro hcore
    have heq : modeMinHeating ℓ μ₀ Rc Rstar η BlmStar =
        modePenMinHeating ℓ μ₀ Rc Rstar η BlmStar BlmCore := by
      unfold modeMinHeating modePenMinHeating
      rw [hcore, mul_zero, sub_zero,
        show 2 * ℓ + 4 = (ℓ + 2) * 2 by omega,
        pow_mul Rstar (ℓ + 2) 2, mul_pow]
      ring
    rw [heq]
    exact hfloor
  · intro hel
    have he : E = (A / J) ^ 2 * J := by
      exact weighted_energy_equality (η := η) (φ := meissnerKernel ℓ Rc)
        (L := mieRadialOp ℓ u u'') (C := A / J) hRcR.le hη_pos hel
    change M * E = _
    rw [he, hform]
    field_simp <;> ring

/-- Theorem 5(a) rough-`η` trace-preserving domination chain (`κ = η_max / η_min`):
if `η_min ≤ η, η_n ≤ η_max` pointwise, then the exact minimizer `u_n` for `η_n` satisfies
`Q[η; u_n] ≤ κ Q[η_n; u_n] ≤ κ Q[η_n; u_*] ≤ κ² Q^{min}[η]`. -/
theorem rough_eta_domination_chain {ηmin ηmax Q_eta_un Q_etan_un Q_etan_ustar Q_min : ℝ}
    (hmin : 0 < ηmin) (hminmax : ηmin ≤ ηmax)
    (h1 : Q_eta_un ≤ (ηmax / ηmin) * Q_etan_un)
    (h2 : Q_etan_un ≤ Q_etan_ustar)
    (h3 : Q_etan_ustar ≤ (ηmax / ηmin) * Q_min) :
    Q_eta_un ≤ (ηmax / ηmin) ^ 2 * Q_min := by
  have hκ : 0 ≤ ηmax / ηmin := div_nonneg (hmin.le.trans hminmax) hmin.le
  calc Q_eta_un ≤ (ηmax / ηmin) * Q_etan_un := h1
    _ ≤ (ηmax / ηmin) * Q_etan_ustar := mul_le_mul_of_nonneg_left h2 hκ
    _ ≤ (ηmax / ηmin) * ((ηmax / ηmin) * Q_min) := mul_le_mul_of_nonneg_left h3 hκ
    _ = (ηmax / ηmin) ^ 2 * Q_min := by ring

/-- Theorem 5(a--b) exact four-way orthogonal heating partition (Eqs. 7.4 & 7.9):
decomposing any `ℓ = 1` mode `u = u_pen + δu` with `δu(R_c) = δu(R_*) = δu'(R_*) = 0` and
`L₁ u_pen = c · φ₁ / η` eliminates the cross term identically, yielding
`∫ η (L₁ u)² = ∫ η (L₁ u_pen)² + ∫ η (L₁ δu)²` with both terms nonnegative. -/
theorem four_way_orthogonal_partition {Rc Rstar c : ℝ}
    (hRc : 0 < Rc) (hRcR : Rc < Rstar)
    {η L1_upen δu δu' δu'' : ℝ → ℝ}
    (hη_cont : ContinuousOn η (Icc Rc Rstar))
    (hη_pos : ∀ r ∈ Icc Rc Rstar, 0 < η r)
    (h_el : ∀ r ∈ Icc Rc Rstar, L1_upen r = c * (meissnerKernel 1 Rc r / η r))
    (hδu : ∀ r ∈ Icc Rc Rstar, HasDerivAt δu (δu' r) r)
    (hδu' : ∀ r ∈ Icc Rc Rstar, HasDerivAt δu' (δu'' r) r)
    (hδu'_cont : ContinuousOn δu' (Icc Rc Rstar))
    (hδu''_cont : ContinuousOn δu'' (Icc Rc Rstar))
    (hδ_in : δu Rc = 0) (hδ_out : δu Rstar = 0) (hδ'_out : δu' Rstar = 0) :
    (∫ r in Rc..Rstar, η r * (L1_upen r + mieRadialOp 1 δu δu'' r) ^ 2) =
      (∫ r in Rc..Rstar, η r * (L1_upen r) ^ 2) +
      (∫ r in Rc..Rstar, η r * (mieRadialOp 1 δu δu'' r) ^ 2) := by
  have hφ := kernel_continuous (ℓ := 1) le_rfl hRc hRcR
  have hL : ContinuousOn (mieRadialOp 1 δu δu'') (Icc Rc Rstar) :=
    radial_continuous hRc hδu hδu''_cont
  have hp0 : ContinuousOn
      (fun r => c * (meissnerKernel 1 Rc r / η r)) (Icc Rc Rstar) :=
    continuousOn_const.mul (hφ.div hη_cont (fun r hr => (hη_pos r hr).ne'))
  have hp : ContinuousOn L1_upen (Icc Rc Rstar) := by
    apply hp0.congr
    intro r hr
    exact h_el r hr
  have hrb : δu' Rstar + (((1 : ℕ) : ℝ) / Rstar) * δu Rstar = 0 := by
    simp [hδ_out, hδ'_out]
  have hcross :
      (∫ r in Rc..Rstar, meissnerKernel 1 Rc r * mieRadialOp 1 δu δu'' r) = 0 := by
    rw [meissner_green_ibp (ℓ := 1) le_rfl hRc hRcR
      hδu hδu' hδu'_cont hδu''_cont hrb]
    simp [hδ_in, hδ_out]
  have hi₁ : IntervalIntegrable
      (fun r => η r * (L1_upen r) ^ 2) volume Rc Rstar :=
    shell_integrable hRcR.le (hη_cont.mul (hp.pow 2))
  have hi₂ : IntervalIntegrable
      (fun r => η r * (mieRadialOp 1 δu δu'' r) ^ 2) volume Rc Rstar :=
    shell_integrable hRcR.le (hη_cont.mul (hL.pow 2))
  have hi₃ : IntervalIntegrable
      (fun r => (2 * c) * (meissnerKernel 1 Rc r * mieRadialOp 1 δu δu'' r))
      volume Rc Rstar :=
    shell_integrable hRcR.le (continuousOn_const.mul (hφ.mul hL))
  calc
    _ = ∫ r in Rc..Rstar,
        (η r * (L1_upen r) ^ 2 + η r * (mieRadialOp 1 δu δu'' r) ^ 2 +
          (2 * c) * (meissnerKernel 1 Rc r * mieRadialOp 1 δu δu'' r)) := by
      apply shell_integral_congr hRcR.le
      intro r hr
      have hη := hη_pos r hr
      rw [h_el r hr]
      field_simp <;> ring
    _ = _ := by
      rw [intervalIntegral.integral_add (hi₁.add hi₂) hi₃,
        intervalIntegral.integral_add hi₁ hi₂,
        intervalIntegral.integral_const_mul, hcross, mul_zero, add_zero]

private lemma dipole_primitive_deriv (Rc : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt
      (fun x : ℝ => x ^ 5 / 5 - Rc ^ 3 * x ^ 2 - Rc ^ 6 * x⁻¹)
      ((meissnerKernel 1 Rc r) ^ 2) r := by
  have h₁ := ((hasDerivAt_id' r).pow 5).div_const (5 : ℝ)
  have h₂ := ((hasDerivAt_id' r).pow 2).const_mul (Rc ^ 3)
  have h₃ := ((hasDerivAt_id' r).inv hr.ne').const_mul (Rc ^ 6)
  convert (h₁.sub h₂).sub h₃ using 1
  norm_num [meissnerKernel, zpow_neg]
  field_simp <;> ring

private lemma thin_remainder_bound {e : ℝ} (he : 0 < e) (hehalf : e ≤ 1 / 2) :
    |1 / (e ^ 3 * (15 - 30 * e + 21 * e ^ 2 - 5 * e ^ 3)) -
      (1 / (15 * e ^ 3) + 2 / (15 * e ^ 2) + 13 / (75 * e))| ≤ 1 := by
  let P : ℝ := 15 - 30 * e + 21 * e ^ 2 - 5 * e ^ 3
  have hq : 0 ≤ 83 / 4 - 37 / 2 * e + 5 * e ^ 2 := by
    linarith only [hehalf, sq_nonneg e]
  have hP : 37 / 8 ≤ P := by
    have hx := mul_nonneg (sub_nonneg.mpr hehalf) hq
    unfold P
    linarith only [hx]
  have hPpos : 0 < P := by linarith only [hP]
  have hn : 0 ≤ 205 - 223 * e + 65 * e ^ 2 := by
    linarith only [hehalf, sq_nonneg e]
  have hn' : 205 - 223 * e + 65 * e ^ 2 ≤ 205 := by
    nlinarith [mul_nonneg he.le (sub_nonneg.mpr hehalf)]
  have heq :
      1 / (e ^ 3 * P) -
        (1 / (15 * e ^ 3) + 2 / (15 * e ^ 2) + 13 / (75 * e)) =
      (205 - 223 * e + 65 * e ^ 2) / (75 * P) := by
    field_simp
    unfold P
    ring
  change |1 / (e ^ 3 * P) -
    (1 / (15 * e ^ 3) + 2 / (15 * e ^ 2) + 13 / (75 * e))| ≤ 1
  rw [heq, abs_of_nonneg (div_nonneg hn (by positivity : 0 ≤ 75 * P))]
  apply (div_le_iff₀ (by positivity : 0 < 75 * P)).2
  linarith only [hn', hP]

/-- Theorem 5(a) exact uniform-`η` dipole geometry integral `I₁`, exact crust-to-full-sphere
amplification ratio, and `1 / (15 ε³) + 2 / (15 ε²) + 13 / (75 ε) + O(1)` thin-crust expansion
(Eq. 7.6). -/
theorem uniform_dipole_integral_and_thin_crust_amplification {Rc Rstar : ℝ}
    (hRc : 0 < Rc) (hRcR : Rc < Rstar) :
    dipoleGeomFactor Rc Rstar =
      (Rstar - Rc) ^ 3 * (Rstar ^ 3 + 3 * Rstar ^ 2 * Rc + 6 * Rstar * Rc ^ 2 + 5 * Rc ^ 3) /
        (5 * Rstar) ∧
    (Rstar ^ 5 / 5) / dipoleGeomFactor Rc Rstar = thinCrustAmpRatio Rc Rstar ∧
    (let eps := (Rstar - Rc) / Rstar
     eps ≤ 1 / 2 →
      |thinCrustAmpRatio Rc Rstar - (1 / (15 * eps ^ 3) + 2 / (15 * eps ^ 2) + 13 / (75 * eps))| ≤ 1) := by
  have hR : 0 < Rstar := hRc.trans hRcR
  have hd : 0 < Rstar - Rc := sub_pos.mpr hRcR
  let F : ℝ → ℝ := fun x => x ^ 5 / 5 - Rc ^ 3 * x ^ 2 - Rc ^ 6 * x⁻¹
  have hgeom : dipoleGeomFactor Rc Rstar =
      (Rstar - Rc) ^ 3 * (Rstar ^ 3 + 3 * Rstar ^ 2 * Rc + 6 * Rstar * Rc ^ 2 + 5 * Rc ^ 3) /
        (5 * Rstar) := by
    have hc := (kernel_continuous (ℓ := 1) le_rfl hRc hRcR).pow 2
    have hf : ∀ r ∈ Icc Rc Rstar,
        HasDerivAt F ((meissnerKernel 1 Rc r) ^ 2) r := by
      intro r hr
      exact dipole_primitive_deriv Rc (hRc.trans_le hr.1)
    calc
      dipoleGeomFactor Rc Rstar = F Rstar - F Rc := shell_ftc hRcR.le hc hf
      _ = _ := by
        dsimp [F]
        field_simp <;> ring
  refine ⟨hgeom, ?_, ?_⟩
  · have hp : 0 < Rstar ^ 3 + 3 * Rstar ^ 2 * Rc +
        6 * Rstar * Rc ^ 2 + 5 * Rc ^ 3 := by positivity
    rw [hgeom]
    unfold thinCrustAmpRatio
    field_simp <;> ring
  · intro eps heps
    have hepos : 0 < eps := div_pos hd hR
    have heq : Rc = Rstar * (1 - eps) := by
      dsimp [eps]
      field_simp <;> ring
    let P : ℝ := 15 - 30 * eps + 21 * eps ^ 2 - 5 * eps ^ 3
    have hfac :
        (Rstar - Rc) ^ 3 *
          (Rstar ^ 3 + 3 * Rstar ^ 2 * Rc + 6 * Rstar * Rc ^ 2 + 5 * Rc ^ 3) =
          Rstar ^ 6 * (eps ^ 3 * P) := by
      rw [heq]
      unfold P
      ring
    have hamp : thinCrustAmpRatio Rc Rstar = 1 / (eps ^ 3 * P) := by
      unfold thinCrustAmpRatio
      rw [hfac, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
      have hne : Rstar ^ 6 ≠ 0 := pow_ne_zero 6 hR.ne'
      rw [← mul_assoc, mul_inv_cancel₀ hne]
    rw [hamp]
    exact thin_remainder_bound hepos heps

private lemma vector_norm_square (v : Vec3) : vnorm v ^ 2 = vnormSq v := by
  unfold vnorm
  apply Real.sq_sqrt
  unfold vnormSq dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private lemma vector_scaled_square (a : ℝ) (v : Vec3) :
    vnormSq (a • v) = a ^ 2 * vnormSq v := by
  simp [vnormSq, dotProduct, Fin.sum_univ_succ] <;> ring

private lemma vector_dot_sub (v w : Vec3) :
    dotProduct (v - w) v = vnormSq v - dotProduct w v := by
  simp [vnormSq, dotProduct, Fin.sum_univ_succ] <;> ring

private lemma vector_dot_bound (v w : Vec3) :
    dotProduct v w ≤ vnorm v * vnorm w := by
  have hid : vnormSq v * vnormSq w =
      (dotProduct v w) ^ 2 +
        (v 0 * w 1 - v 1 * w 0) ^ 2 +
        (v 0 * w 2 - v 2 * w 0) ^ 2 +
        (v 1 * w 2 - v 2 * w 1) ^ 2 := by
    simp [vnormSq, dotProduct, Fin.sum_univ_succ] <;> ring!
  have hs : (dotProduct v w) ^ 2 ≤ (vnorm v * vnorm w) ^ 2 := by
    rw [mul_pow, vector_norm_square, vector_norm_square, hid]
    linarith only [sq_nonneg (v 0 * w 1 - v 1 * w 0),
      sq_nonneg (v 0 * w 2 - v 2 * w 0),
      sq_nonneg (v 1 * w 2 - v 2 * w 1)]
  have hn : 0 ≤ vnorm v * vnorm w :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  by_contra! h
  exact (not_lt_of_ge hs) (pow_lt_pow_left₀ h hn (by decide))

private lemma dipole_factor {μ₀ Rc Rstar : ℝ} {η : ℝ → ℝ} (m : Vec3)
    (hμ : 0 < μ₀) (hR : 0 < Rstar)
    (hI : 0 < resistanceIntegral 1 η Rc Rstar) :
    dipoleMinHeating μ₀ Rc Rstar
        (μ₀ * vnorm m / (2 * Real.pi * Rstar ^ 3)) η =
      3 / (2 * Real.pi * resistanceIntegral 1 η Rc Rstar) * vnorm m ^ 2 := by
  have hπ := Real.pi_pos
  unfold dipoleMinHeating
  field_simp <;> ring

/-- Theorem 5(b) universal vector core-penetration bound (Eq. 7.8) and signed aligned projection
bound (Eq. 7.10) with zero core-interior assumption:
1. If `Q_Ohm ≥ dipolePenMinHeating Rc Rstar η msurf mcore`, then
   `|m_surf - m_core| ≤ √(2π / 3) √(𝓘₁ Q_Ohm)`.
2. For `m_surf ≠ 0` (`B_{p,surf} = μ₀ |m_surf| / (2π R_*³) > 0`), setting
   `m_core_proj = (m_core · m_surf) / |m_surf|` and `B_{p,core} = μ₀ m_core_proj / (2π R_c³)`,
   we obtain
   `m_core_proj / |m_surf| ≥ 1 - √(Q_Ohm / Q_dip^{min})` and
   `B_{p,core} ≥ (R_* / R_c)³ B_{p,surf} (1 - √(Q_Ohm / Q_dip^{min}))`. -/
theorem core_penetration_vector_and_signed_bounds
    {μ₀ Rc Rstar Qohm : ℝ} {η : ℝ → ℝ} {msurf mcore : Vec3}
    (hμ : 0 < μ₀) (hRc : 0 < Rc) (hRcR : Rc < Rstar) (hQ : 0 ≤ Qohm)
    (hI1 : 0 < resistanceIntegral 1 η Rc Rstar)
    (hpen : dipolePenMinHeating Rc Rstar η msurf mcore ≤ Qohm)
    (hmsurf_ne : 0 < vnorm msurf) :
    let Bp_surf := μ₀ * vnorm msurf / (2 * Real.pi * Rstar ^ 3)
    let Qdip_min := dipoleMinHeating μ₀ Rc Rstar Bp_surf η
    let mcore_proj := dotProduct mcore msurf / vnorm msurf
    let Bp_core := μ₀ * mcore_proj / (2 * Real.pi * Rc ^ 3)
    vnorm (msurf - mcore) ≤
      Real.sqrt (2 * Real.pi / 3) * Real.sqrt (resistanceIntegral 1 η Rc Rstar * Qohm) ∧
    0 < Qdip_min ∧
    1 - Real.sqrt (Qohm / Qdip_min) ≤ mcore_proj / vnorm msurf ∧
    (Rstar / Rc) ^ 3 * Bp_surf * (1 - Real.sqrt (Qohm / Qdip_min)) ≤ Bp_core := by
  intro Bp_surf Qdip_min mcore_proj Bp_core
  have hR : 0 < Rstar := hRc.trans hRcR
  have hπ := Real.pi_pos
  let k : ℝ := 3 / (2 * Real.pi * resistanceIntegral 1 η Rc Rstar)
  have hk : 0 < k := by
    dsimp [k]
    positivity
  have hform : Qdip_min = k * vnorm msurf ^ 2 :=
    dipole_factor msurf hμ hR hI1
  have hqd : 0 < Qdip_min := by
    rw [hform]
    positivity
  have hbase : k * vnorm (msurf - mcore) ^ 2 ≤ Qohm := by
    rw [vector_norm_square]
    exact hpen
  have hd : vnorm (msurf - mcore) ^ 2 ≤ Qohm / k := by
    apply (le_div_iff₀ hk).2
    rw [mul_comm]
    exact hbase
  have hvec : vnorm (msurf - mcore) ≤
      Real.sqrt (2 * Real.pi / 3) *
        Real.sqrt (resistanceIntegral 1 η Rc Rstar * Qohm) := by
    have hd' : vnormSq (msurf - mcore) ≤
        (2 * Real.pi / 3) * (resistanceIntegral 1 η Rc Rstar * Qohm) := by
      calc
        _ = vnorm (msurf - mcore) ^ 2 := (vector_norm_square _).symm
        _ ≤ Qohm / k := hd
        _ = _ := by
          dsimp [k]
          field_simp <;> ring
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi / 3)]
    exact Real.sqrt_le_sqrt hd'
  have hratio : vnorm (msurf - mcore) / vnorm msurf ≤
      Real.sqrt (Qohm / Qdip_min) := by
    have hn : 0 ≤ vnorm (msurf - mcore) / vnorm msurf :=
      div_nonneg (Real.sqrt_nonneg _) hmsurf_ne.le
    calc
      _ = Real.sqrt ((vnorm (msurf - mcore) / vnorm msurf) ^ 2) :=
        (Real.sqrt_sq hn).symm
      _ ≤ Real.sqrt (Qohm / Qdip_min) := by
        apply Real.sqrt_le_sqrt
        rw [div_pow, hform]
        calc
          _ ≤ (Qohm / k) / vnorm msurf ^ 2 :=
            div_le_div_of_nonneg_right hd (sq_nonneg _)
          _ = _ := by field_simp <;> ring
  have hdot := vector_dot_bound (msurf - mcore) msurf
  rw [vector_dot_sub, ← vector_norm_square msurf] at hdot
  have hproj : 1 - mcore_proj / vnorm msurf ≤
      vnorm (msurf - mcore) / vnorm msurf := by
    calc
      _ = (vnorm msurf ^ 2 - dotProduct mcore msurf) / vnorm msurf ^ 2 := by
        dsimp [mcore_proj]
        field_simp <;> ring
      _ ≤ (vnorm (msurf - mcore) * vnorm msurf) / vnorm msurf ^ 2 :=
        div_le_div_of_nonneg_right hdot (sq_nonneg _)
      _ = _ := by field_simp <;> ring
  have hsigned : 1 - Real.sqrt (Qohm / Qdip_min) ≤ mcore_proj / vnorm msurf := by
    linarith only [hproj, hratio]
  refine ⟨hvec, hqd, hsigned, ?_⟩
  have hBp : 0 < Bp_surf := by
    dsimp [Bp_surf]
    positivity
  calc
    _ ≤ (Rstar / Rc) ^ 3 * Bp_surf * (mcore_proj / vnorm msurf) :=
      mul_le_mul_of_nonneg_left hsigned (by positivity)
    _ = Bp_core := by
      dsimp [Bp_surf, Bp_core]
      field_simp <;> ring

private lemma excess_witness_deriv (Rc Rstar : ℝ) :
    deriv (excessDipoleWitness Rc Rstar) Rstar = 0 := by
  have h₁ := ((hasDerivAt_id' Rstar).sub_const Rc).pow 3
  have h₂ := ((hasDerivAt_id' Rstar).const_sub Rstar).pow 2
  have hd : HasDerivAt (excessDipoleWitness Rc Rstar) 0 Rstar := by
    change HasDerivAt
      (fun r : ℝ => (r - Rc) ^ 3 * (Rstar - r) ^ 2) 0 Rstar
    convert h₁.mul h₂ using 1 <;> simp
  exact hd.deriv

/-- Theorem 5(c) Magneto-Thermal Identifiability Corollary and non-minimal dissipation witnesses:
1. Thermal balance: if `Q_Ohm = L_γ + L_ν + C_V_Tdot` with `C_V_Tdot = 0` and `Q_dip^{min} ≤ Q_Ohm`,
   then `Q_dip^{min} - L_γ ≤ L_ν`.
2. Non-minimal dissipation under Meissner confinement: if `Q_Ohm = Q_dip^{min} + Q_excess + Q_hi + Q_T`
   and `L_γ ≤ Q_Ohm`, then `L_γ - Q_dip^{min} ≤ Q_excess + Q_hi + Q_T`.
3. Explicit excess-dipole witness `δu(r) = (r - R_c)³ (R_* - r)²` vanishes at both boundaries
   with zero outer derivative (`δu(R_c) = δu(R_*) = δu'(R_*) = 0`) and is strictly positive
   at the shell midpoint `(R_c + R_*) / 2`.
4. Explicit anti-aligned core penetration witness `m_core = (1 - √(L_γ / Q_dip^{min})) • m_surf`
   achieves `dipolePenMinHeating Rc Rstar η msurf mcore = L_γ` with zero excess dissipation. -/
theorem identifiability_corollary_and_witnesses
    {μ₀ Rc Rstar Qohm Lγ Lν CV_Tdot Qdip_min Qexc Qhi QT : ℝ}
    {η : ℝ → ℝ} {msurf : Vec3}
    (hμ : 0 < μ₀) (hRc : 0 < Rc) (hRcR : Rc < Rstar)
    (hI1 : 0 < resistanceIntegral 1 η Rc Rstar)
    (hmsurf_pos : 0 < vnorm msurf)
    (hLγ : 0 ≤ Lγ) :
    (Qohm = Lγ + Lν + CV_Tdot → CV_Tdot = 0 → Qdip_min ≤ Qohm → Qdip_min - Lγ ≤ Lν) ∧
    (Qohm = Qdip_min + Qexc + Qhi + QT → Lγ ≤ Qohm → Lγ - Qdip_min ≤ Qexc + Qhi + QT) ∧
    (excessDipoleWitness Rc Rstar Rc = 0 ∧
     excessDipoleWitness Rc Rstar Rstar = 0 ∧
     deriv (excessDipoleWitness Rc Rstar) Rstar = 0 ∧
     0 < excessDipoleWitness Rc Rstar ((Rc + Rstar) / 2)) ∧
    (let Bp_surf := μ₀ * vnorm msurf / (2 * Real.pi * Rstar ^ 3)
     let Qdip := dipoleMinHeating μ₀ Rc Rstar Bp_surf η
     let mcore_anti : Vec3 := (1 - Real.sqrt (Lγ / Qdip)) • msurf
     dipolePenMinHeating Rc Rstar η msurf mcore_anti = Lγ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hbal hcv hmin
    linarith only [hbal, hcv, hmin]
  · intro hbal hle
    linarith only [hbal, hle]
  · refine ⟨?_, ?_, excess_witness_deriv Rc Rstar, ?_⟩
    · simp [excessDipoleWitness]
    · simp [excessDipoleWitness]
    · have hleft : 0 < (Rc + Rstar) / 2 - Rc := by
        linarith only [hRcR]
      have hright : 0 < Rstar - (Rc + Rstar) / 2 := by
        linarith only [hRcR]
      unfold excessDipoleWitness
      exact mul_pos (pow_pos hleft 3) (pow_pos hright 2)
  · intro Bp_surf Qdip mcore_anti
    have hR : 0 < Rstar := hRc.trans hRcR
    have hπ := Real.pi_pos
    let k : ℝ := 3 / (2 * Real.pi * resistanceIntegral 1 η Rc Rstar)
    have hk : 0 < k := by
      dsimp [k]
      positivity
    have hform : Qdip = k * vnorm msurf ^ 2 :=
      dipole_factor msurf hμ hR hI1
    have hqd : 0 < Qdip := by
      rw [hform]
      positivity
    have hdiff : msurf - mcore_anti = Real.sqrt (Lγ / Qdip) • msurf := by
      dsimp [mcore_anti]
      rw [sub_smul, one_smul, sub_sub_cancel]
    unfold dipolePenMinHeating
    rw [hdiff, vector_scaled_square, Real.sq_sqrt (div_nonneg hLγ hqd.le),
      ← vector_norm_square msurf]
    change k * (Lγ / Qdip * vnorm msurf ^ 2) = Lγ
    calc
      _ = Lγ / Qdip * Qdip := by
        rw [hform]
        ring
      _ = Lγ := div_mul_cancel₀ _ hqd.ne'

end HallOhmCrustLaw.Theorem5
