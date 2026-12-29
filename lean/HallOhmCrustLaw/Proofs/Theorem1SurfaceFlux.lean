-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HallOhmCrustLaw.Defs
public import HallOhmCrustLaw.Proofs.Lemma21EnergyGap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Theorem 1: Surface Polarity-Inversion Law, Kinematically Sharp 3/2 Dipole Ceiling,
# and Finite-`η` Space--Time Ohmic Mode-Growth Floor
-/

noncomputable section

namespace HallOhmCrustLaw.Theorem1

open MeasureTheory Set Filter Topology

/-- Theorem 1(a) pointwise Hall--vacuum polarity-inversion identity:
when `|n| = 1` and normal current vanishes (`J · n = 0`), the tangential Hall electric field is
`E_{H,∥} = χ B_n (J_∥ × n) = -B_n (v_{e,∥} × n)`, vanishes pointwise on every polarity-inversion
locus `B_n = 0`, and obeys `E_{H,∥} × n = B_n v_{e,∥}`. -/
theorem polarity_inversion_identity (χ : ℝ) (n J B : Vec3)
    (hn : IsUnitVec n) (hJn : dotProduct J n = 0) :
    tangProj n (hallElectric χ J B) = (χ * dotProduct B n) • crossProduct (tangProj n J) n ∧
    tangProj n (hallElectric χ J B) = (-(dotProduct B n)) • crossProduct (electronVel χ (tangProj n J)) n ∧
    (dotProduct B n = 0 → tangProj n (hallElectric χ J B) = 0) ∧
    crossProduct (tangProj n (hallElectric χ J B)) n =
      (dotProduct B n) • electronVel χ (tangProj n J) := by
  have hn' : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by
    simpa [IsUnitVec, vnormSq, dotProduct, Fin.sum_univ_three] using hn
  have htang_eq : ∀ v : Vec3, tangProj n v = v - (dotProduct v n) • n := by
    intro v
    ext i
    fin_cases i
    · simp [tangProj, dotProduct, crossProduct, Fin.sum_univ_three]; linear_combination v 0 * hn'
    · simp [tangProj, dotProduct, crossProduct, Fin.sum_univ_three]; linear_combination v 1 * hn'
    · simp [tangProj, dotProduct, crossProduct, Fin.sum_univ_three]; linear_combination v 2 * hn'
  have hJpar : tangProj n J = J := by
    rw [htang_eq J, hJn, zero_smul, sub_zero]
  have hcross_eq : crossProduct (crossProduct J B) n =
      (dotProduct J n) • B - (dotProduct B n) • J := by
    ext i
    fin_cases i <;>
      simp [dotProduct, crossProduct, Fin.sum_univ_three] <;> ring
  have h1 : tangProj n (hallElectric χ J B) =
      (χ * dotProduct B n) • crossProduct (tangProj n J) n := by
    rw [hJpar]
    have hlin : tangProj n (hallElectric χ J B) = χ • crossProduct n (crossProduct (crossProduct J B) n) := by
      ext i
      fin_cases i <;> simp [tangProj, hallElectric, crossProduct] <;> ring
    rw [hlin, hcross_eq, hJn, zero_smul, zero_sub]
    ext i
    fin_cases i <;> simp [crossProduct] <;> ring
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [h1]
    ext i
    fin_cases i <;> simp [electronVel, crossProduct] <;> ring
  · intro hBn
    rw [h1, hBn, mul_zero, zero_smul]
  · rw [h1, hJpar]
    have h2 : crossProduct (crossProduct J n) n = (dotProduct J n) • n - (vnormSq n) • J := by
      ext i
      fin_cases i <;> simp [vnormSq, dotProduct, crossProduct, Fin.sum_univ_three] <;> ring
    have hlin2 : crossProduct ((χ * dotProduct B n) • crossProduct J n) n =
        (χ * dotProduct B n) • crossProduct (crossProduct J n) n := by
      ext i
      fin_cases i <;> simp [crossProduct] <;> ring
    rw [hlin2, h2, hJn, hn, zero_smul, zero_sub, one_smul]
    ext i
    fin_cases i <;> simp [electronVel] <;> ring

/-- Theorem 1(a) line-integral orientation identity on `∂Γ_+(t)`:
`(η (J_∥ × n)) · ν = η (J_∥ · (n × ν))` where `t̂ = n × ν` is the positively oriented tangent. -/
theorem conormal_tangent_identity (η : ℝ) (n ν Jpar : Vec3) :
    dotProduct (η • crossProduct Jpar n) ν = η * dotProduct Jpar (crossProduct n ν) := by
  simp [dotProduct, crossProduct, Fin.sum_univ_three]
  ring

private lemma segmentIntegrable {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable
  rwa [uIcc_of_le hab]

private lemma segmentFTC {a b : ℝ} {F f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Icc a b, HasDerivAt F (f x) x) :
    (∫ x in a..b, f x) = F b - F a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (segmentIntegrable hab hf)
  intro x hx
  rw [uIcc_of_le hab] at hx
  exact hd x hx

private lemma segmentCongr {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, f x = g x) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hab] at hx
  exact h x hx

private lemma segmentMono {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b))
    (h : ∀ x ∈ Icc a b, f x ≤ g x) :
    (∫ x in a..b, f x) ≤ ∫ x in a..b, g x := by
  exact intervalIntegral.integral_mono_on hab
    (segmentIntegrable hab hf) (segmentIntegrable hab hg) h

private lemma splitIntegral {f : ℝ → ℝ} (hf : Continuous f) (a b c : ℝ) :
    (∫ x in a..c, f x) = (∫ x in a..b, f x) + ∫ x in b..c, f x := by
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable a b) (hf.intervalIntegrable b c)).symm

private lemma oddIntegralAbs (f : ℝ → ℝ) (hf : ∀ x, f (-x) = -f x) (s : ℝ) :
    (∫ x in (0 : ℝ)..s, f x) = ∫ x in (0 : ℝ)..|s|, f x := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
  rw [abs_of_nonpos hs]
  calc
    (∫ x in (0 : ℝ)..s, f x) = -(∫ x in (0 : ℝ)..s, f (-x)) := by
      simp_rw [hf]
      rw [intervalIntegral.integral_neg, neg_neg]
    _ = ∫ x in (0 : ℝ)..-s, f x := by
      simp only [intervalIntegral.integral_comp_neg, neg_zero, neg_neg]
      <;> rw [intervalIntegral.integral_symm, neg_neg]

/-- Uniform approximation of `|s|` by the regularized primitive `A_ε(s) = ∫₀^s σ₁(ξ/ε) dξ`:
`|A_ε(s) - |s|| ≤ ε` uniformly on `ℝ` (Theorem 1(a), proof step 3). -/
theorem regAbs_approx_abs {σ₁ : ℝ → ℝ}
    (hσ_cont : Continuous σ₁)
    (hσ_odd : ∀ z, σ₁ (-z) = -σ₁ z)
    (hσ_mono : Monotone σ₁)
    (hσ_one : ∀ z, 1 ≤ z → σ₁ z = 1)
    {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    |regAbs σ₁ ε s - (|s|)| ≤ ε := by
  have hzero : σ₁ 0 = 0 := by
    have h := hσ_odd 0
    rw [neg_zero] at h
    linarith
  let f : ℝ → ℝ := fun x => σ₁ (x / ε)
  have hf : Continuous f := hσ_cont.comp (continuous_id.div_const ε)
  have hodd : ∀ x, f (-x) = -f x := by
    intro x
    simp only [f, neg_div, hσ_odd]
  have hpos : ∀ x, 0 ≤ x → 0 ≤ f x := by
    intro x hx
    exact hzero.ge.trans (hσ_mono (div_nonneg hx hε.le))
  have hone : ∀ x, ε ≤ x → f x = 1 := by
    intro x hx
    exact hσ_one _ ((one_le_div hε).mpr hx)
  have hle : ∀ x, f x ≤ 1 := by
    intro x
    rcases le_total (x / ε) 1 with hx | hx
    · exact (hσ_mono hx).trans_eq (hσ_one 1 le_rfl)
    · exact (hσ_one _ hx).le
  have hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ ∫ x in (0 : ℝ)..t, f x := by
    intro t ht
    exact intervalIntegral.integral_nonneg ht (fun x hx => hpos x hx.1)
  have hu : (∫ x in (0 : ℝ)..|s|, f x) ≤ |s| := by
    calc
      _ ≤ ∫ _x in (0 : ℝ)..|s|, (1 : ℝ) :=
        segmentMono (abs_nonneg s) hf.continuousOn continuousOn_const
          (fun x _ => hle x)
      _ = |s| := by simp [intervalIntegral.integral_const, smul_eq_mul]
  have hl : |s| - ε ≤ ∫ x in (0 : ℝ)..|s|, f x := by
    rcases le_total |s| ε with hs | hs
    · exact (sub_nonpos.mpr hs).trans (hnonneg _ (abs_nonneg s))
    have htail : (∫ x in ε..|s|, f x) = |s| - ε := by
      calc
        _ = ∫ _x in ε..|s|, (1 : ℝ) :=
          segmentCongr hs (fun x hx => hone x hx.1)
        _ = _ := by simp [intervalIntegral.integral_const, smul_eq_mul]
    rw [splitIntegral hf 0 ε |s|, htail]
    linarith only [hnonneg ε hε.le]
  change |(∫ x in (0 : ℝ)..s, f x) - (|s|)| ≤ ε
  rw [oddIntegralAbs f hodd s, abs_le]
  constructor
  · linarith only [hl]
  · linarith only [hu, hε]

/-- Uniform `O(ε)` bound on the auxiliary Hall-drift primitive `G_ε(s) = ∫₀^s ξ σ_ε'(ξ) dξ`:
`|G_ε(s)| ≤ ε ∫₀¹ z σ₁'(z) dz` uniformly for all `s ∈ ℝ` (Theorem 1(a), proof step 3). -/
theorem regDriftAux_bound {σ₁ σ₁' : ℝ → ℝ}
    (hσ_deriv : ∀ z, HasDerivAt σ₁ (σ₁' z) z)
    (hσ'_cont : Continuous σ₁')
    (hσ'_nonneg : ∀ z, 0 ≤ σ₁' z)
    (hσ'_even : ∀ z, σ₁' (-z) = σ₁' z)
    (hσ'_zero : ∀ z, 1 ≤ |z| → σ₁' z = 0)
    {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    |regDriftAux σ₁' ε s| ≤ ε * (∫ z in (0 : ℝ)..1, z * σ₁' z) := by
  let f : ℝ → ℝ := fun x => x * (σ₁' (x / ε) / ε)
  let g : ℝ → ℝ := fun z => z * σ₁' z
  let t : ℝ := |s| * ε⁻¹
  have ht : 0 ≤ t := mul_nonneg (abs_nonneg s) (inv_nonneg.mpr hε.le)
  have hg : Continuous g := continuous_id.mul hσ'_cont
  have hodd : ∀ x, f (-x) = -f x := by
    intro x
    simp only [f, neg_div, hσ'_even, neg_mul]
  have hscale : regDriftAux σ₁' ε s = ε * (∫ z in (0 : ℝ)..t, g z) := by
    change (∫ x in (0 : ℝ)..s, f x) = _
    rw [oddIntegralAbs f hodd s]
    have heq : f = fun x => g (x * ε⁻¹) := by
      funext x
      simp only [f, g, div_eq_mul_inv]
      ring
    rw [heq, intervalIntegral.integral_comp_mul_right] <;>
      simp [t, hε.ne', smul_eq_mul]
  have hpos : ∀ z, 0 ≤ z → 0 ≤ g z := by
    intro z hz
    exact mul_nonneg hz (hσ'_nonneg z)
  have hi : 0 ≤ ∫ z in (0 : ℝ)..t, g z :=
    intervalIntegral.integral_nonneg ht (fun z hz => hpos z hz.1)
  have hle : (∫ z in (0 : ℝ)..t, g z) ≤ ∫ z in (0 : ℝ)..1, g z := by
    rcases le_total t 1 with ht1 | ht1
    · rw [splitIntegral hg 0 t 1]
      exact le_add_of_nonneg_right
        (intervalIntegral.integral_nonneg ht1 (fun z hz => hpos z (ht.trans hz.1)))
    · have htail : (∫ z in (1 : ℝ)..t, g z) = 0 := by
        calc
          _ = ∫ _z in (1 : ℝ)..t, (0 : ℝ) := by
            apply segmentCongr ht1
            intro z hz
            have hz' : 1 ≤ |z| := hz.1.trans (le_abs_self z)
            simp [g, hσ'_zero z hz']
          _ = 0 := by simp
      rw [splitIntegral hg 0 1 t, htail, add_zero]
  rw [hscale, abs_of_nonneg (mul_nonneg hε.le hi)]
  exact mul_le_mul_of_nonneg_left hle hε.le

/-- Theorem 1(a) regularized `L¹` flux limit (Eq. 3.3): if the regularized balance obeys
`A_ε_diff ε = drift_term ε + ohmic_term ε` with `|A_ε_diff ε - (Φ(T) - Φ(0))| ≤ C₁ ε` and
`|drift_term ε| ≤ C₂ ε` for all `ε > 0`, then `ohmic_term ε → Φ(T) - Φ(0)` as `ε → 0⁺`
(the Hall drift vanishes identically in the limit), and when `ohmic_term ≡ 0` (`η|_{Γ_out} ≡ 0`),
`Φ(T) = Φ(0)`. -/
theorem reg_flux_limit {Phi0 PhiT C₁ C₂ : ℝ} {A_diff drift ohmic : ℝ → ℝ}
    (hbal : ∀ ε > 0, A_diff ε = drift ε + ohmic ε)
    (hA : ∀ ε > 0, |A_diff ε - (PhiT - Phi0)| ≤ C₁ * ε)
    (hD : ∀ ε > 0, |drift ε| ≤ C₂ * ε) :
    Tendsto ohmic (𝓝[>] 0) (𝓝 (PhiT - Phi0)) ∧
    ((∀ ε > 0, ohmic ε = 0) → PhiT = Phi0) := by
  have hsmall : Tendsto (fun x : ℝ => (C₁ + C₂) * x)
      (𝓝[>] 0) (𝓝 ((C₁ + C₂) * 0)) :=
    (show Continuous (fun x : ℝ => (C₁ + C₂) * x) by fun_prop).continuousWithinAt
  rw [mul_zero] at hsmall
  have ht : Tendsto ohmic (𝓝[>] 0) (𝓝 (PhiT - Phi0)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [self_mem_nhdsWithin, hsmall.eventually (Iio_mem_nhds hδ)]
      with x hx hbound
    change 0 < x at hx
    change (C₁ + C₂) * x < δ at hbound
    have ha := abs_le.mp (hA x hx)
    have hd := abs_le.mp (hD x hx)
    have hb := hbal x hx
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ha.1, ha.2, hd.1, hd.2]
  refine ⟨ht, ?_⟩
  intro hz
  have ht0 : Tendsto ohmic (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hz x hx).symm
  exact sub_eq_zero.mp (tendsto_nhds_unique ht ht0)

/-- Theorem 1(b)(ii) ideal-Hall buried-field non-emergence barrier via `L²` Grönwall inequality:
if `I₂(t) ≥ 0` satisfies `I₂'(t) ≤ M(t) I₂(t)` on `(0, T)` with `M` continuous and `I₂(0) = 0`,
then `I₂(t) = 0` for all `t ∈ [0, T]`. -/
theorem buried_field_nonemergence {T : ℝ} (hT : 0 ≤ T) {I₂ I₂' M : ℝ → ℝ}
    (hI_cont : ContinuousOn I₂ (Icc 0 T))
    (hI_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ I₂ t)
    (hI_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt I₂ (I₂' t) t)
    (hM_cont : ContinuousOn M (Icc 0 T))
    (hgron : ∀ t ∈ Ioo 0 T, I₂' t ≤ M t * I₂ t)
    (h0 : I₂ 0 = 0) :
    ∀ t ∈ Icc 0 T, I₂ t = 0 := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hM_cont
  have hdecay : ∀ t ∈ Ioo 0 T, I₂' t ≤ -2 * (-K / 2) * I₂ t := by
    intro t ht
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    have hm : M t ≤ K := by
      apply (le_abs_self (M t)).trans
      simpa only [Real.norm_eq_abs] using hK t ht'
    calc
      I₂' t ≤ M t * I₂ t := hgron t ht
      _ ≤ K * I₂ t := mul_le_mul_of_nonneg_right hm (hI_nonneg t ht')
      _ = -2 * (-K / 2) * I₂ t := by ring
  have hbound := Lemma21.energy_decay_gronwall
    (lam1 := -K / 2) hT hI_cont hI_deriv hdecay
  intro t ht
  have hu := hbound t ht
  rw [h0, zero_mul] at hu
  exact le_antisymm hu (hI_nonneg t ht)

private lemma unitDotBound {u v : Vec3} (hu : IsUnitVec u) (hv : IsUnitVec v) :
    |u 0 * v 0 + u 1 * v 1 + u 2 * v 2| ≤ 1 := by
  simp only [IsUnitVec, vnormSq, dotProduct, Fin.sum_univ_three] at hu hv
  rw [abs_le]
  constructor
  · nlinarith only [hu, hv, sq_nonneg (u 0 + v 0),
      sq_nonneg (u 1 + v 1), sq_nonneg (u 2 + v 2)]
  · nlinarith only [hu, hv, sq_nonneg (u 0 - v 0),
      sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2)]

private lemma vnormScale (c : ℝ) (hc : 0 ≤ c) (v : Vec3) :
    vnorm (c • v) = c * vnorm v := by
  have hs : vnormSq (c • v) = c ^ 2 * vnormSq v := by
    simp [vnormSq, dotProduct, Fin.sum_univ_three]
    ring
  unfold vnorm
  rw [hs, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma normDirection (v : Vec3) (hv : 0 < vnorm v) :
    ∃ w : Vec3, IsUnitVec w ∧
      v 0 * w 0 + v 1 * w 1 + v 2 * w 2 = vnorm v := by
  have hq : 0 ≤ vnormSq v := by
    simp only [vnormSq, dotProduct, Fin.sum_univ_three]
    nlinarith only [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have hs : vnorm v ^ 2 = vnormSq v := Real.sq_sqrt hq
  simp only [vnormSq, dotProduct, Fin.sum_univ_three] at hs
  let w : Vec3 := fun i => v i / vnorm v
  refine ⟨w, ?_, ?_⟩
  · simp only [IsUnitVec, vnormSq, dotProduct, Fin.sum_univ_three, w]
    field_simp
    <;> nlinarith only [hs]
  · simp only [w]
    field_simp
    <;> nlinarith only [hs]

/-- Theorem 1(b)(iii) general 3D spherical dipole ceiling (Eq. 3.4):
for any measure space `(X, μ)`, integrable surface normal field `B_r`, and measurable unit-vector
field `r̂ : X → ℝ³` (`|r̂(x)| = 1`), the dipole vector
`m = (3 R_* / (2 μ₀)) ∫ B_r r̂ dμ` obeys `|m| ≤ (3 R_* / (2 μ₀)) ∫ |B_r| dμ`. -/
theorem dipole_ceiling_general {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {μ₀ Rstar : ℝ} (hμ : 0 < μ₀) (hR : 0 < Rstar)
    {Br : X → ℝ} {rhat : X → Vec3}
    (hBr_int : Integrable Br μ)
    (hunit : ∀ x, IsUnitVec (rhat x))
    (hcomp_int : ∀ i : Fin 3, Integrable (fun x => Br x * rhat x i) μ) :
    vnorm ((3 * Rstar / (2 * μ₀)) • (fun i : Fin 3 => ∫ x, Br x * rhat x i ∂μ)) ≤
      (3 * Rstar / (2 * μ₀)) * (∫ x, |Br x| ∂μ) := by
  let c : ℝ := 3 * Rstar / (2 * μ₀)
  let v : Vec3 := fun i => ∫ x, Br x * rhat x i ∂μ
  have hc : 0 < c := by
    dsimp [c]
    positivity
  change vnorm (c • v) ≤ c * (∫ x, |Br x| ∂μ)
  rw [vnormScale c hc.le v]
  apply mul_le_mul_of_nonneg_left _ hc.le
  have hv : 0 ≤ vnorm v := Real.sqrt_nonneg _
  rcases hv.eq_or_lt with hz | hp
  · rw [← hz]
    exact MeasureTheory.integral_nonneg (fun x => abs_nonneg (Br x))
  obtain ⟨w, hw, hdot⟩ := normDirection v hp
  let F : Fin 3 → X → ℝ := fun i x => Br x * rhat x i * w i
  have hi : ∀ i, Integrable (F i) μ := fun i => (hcomp_int i).mul_const (w i)
  have heq : (∫ x, (F 0 x + F 1 x + F 2 x) ∂μ) = vnorm v := by
    have hi01 : Integrable (fun x => F 0 x + F 1 x) μ :=
      (hi 0).add (hi 1)
    rw [MeasureTheory.integral_add hi01 (hi 2),
      MeasureTheory.integral_add (hi 0) (hi 1)]
    simp only [F, MeasureTheory.integral_mul_const]
    exact hdot
  rw [← heq]
  refine MeasureTheory.integral_mono (((hi 0).add (hi 1)).add (hi 2)) hBr_int.abs ?_
  intro x
  change F 0 x + F 1 x + F 2 x ≤ |Br x|
  calc
    _ = Br x * (rhat x 0 * w 0 + rhat x 1 * w 1 + rhat x 2 * w 2) := by
      dsimp [F]
      ring
    _ ≤ |Br x * (rhat x 0 * w 0 + rhat x 1 * w 1 + rhat x 2 * w 2)| :=
      le_abs_self _
    _ ≤ |Br x| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (unitDotBound (hunit x) hw)

private lemma surfaceSquareDeriv {f : ℝ → ℝ} {x d : ℝ}
    (hf : HasDerivAt f d x) :
    HasDerivAt (fun t => f t ^ 2) (d * f x + f x * d) x := by
  simp only [pow_two]
  exact hf.mul hf

private lemma surfaceCubeDeriv {f : ℝ → ℝ} {x d : ℝ}
    (hf : HasDerivAt f d x) :
    HasDerivAt (fun t => f t ^ 3)
      ((d * f x + f x * d) * f x + f x ^ 2 * d) x := by
  have heq : (fun t => f t ^ 3) = (fun t => f t ^ 2 * f t) := by
    funext t
    ring
  rw [heq]
  exact (surfaceSquareDeriv hf).mul hf

private lemma cosSinIntegral (B : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, B * Real.cos x * Real.sin x) =
      (-B / 2) * Real.cos b ^ 2 - (-B / 2) * Real.cos a ^ 2 := by
  refine segmentFTC (F := fun x => (-B / 2) * Real.cos x ^ 2) hab
    (by fun_prop) ?_
  intro x _
  convert (surfaceSquareDeriv (Real.hasDerivAt_cos x)).const_mul (-B / 2) using 1 <;>
    norm_num <;> ring

private lemma cosSqSinIntegral (B : ℝ) :
    (∫ x in (0 : ℝ)..Real.pi, B * Real.cos x * Real.cos x * Real.sin x) =
      2 * B / 3 := by
  have hd : ∀ x ∈ Icc (0 : ℝ) Real.pi,
      HasDerivAt (fun t => (-B / 3) * Real.cos t ^ 3)
        (B * Real.cos x * Real.cos x * Real.sin x) x := by
    intro x _
    convert (surfaceCubeDeriv (Real.hasDerivAt_cos x)).const_mul (-B / 3) using 1 <;>
      norm_num <;> ring
  rw [segmentFTC Real.pi_pos.le (by fun_prop) hd]
  rw [Real.cos_pi, Real.cos_zero]
  ring

private lemma absCosSinIntegral {B : ℝ} (hB : 0 < B) :
    (∫ x in (0 : ℝ)..Real.pi, |B * Real.cos x| * Real.sin x) = B := by
  have hp : 0 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hp' : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hf : Continuous (fun x : ℝ => |B * Real.cos x| * Real.sin x) := by
    fun_prop
  have hleft :
      (∫ x in (0 : ℝ)..Real.pi / 2, |B * Real.cos x| * Real.sin x) =
        ∫ x in (0 : ℝ)..Real.pi / 2, B * Real.cos x * Real.sin x := by
    apply segmentCongr hp
    intro x hx
    have hcos : Real.cos (Real.pi / 2) ≤ Real.cos x :=
      Real.cos_le_cos_of_nonneg_of_le_pi hx.1 hp' hx.2
    rw [Real.cos_pi_div_two] at hcos
    rw [abs_of_nonneg (mul_nonneg hB.le hcos)]
  have hright :
      (∫ x in Real.pi / 2..Real.pi, |B * Real.cos x| * Real.sin x) =
        ∫ x in Real.pi / 2..Real.pi, (-B) * Real.cos x * Real.sin x := by
    apply segmentCongr hp'
    intro x hx
    have hcos : Real.cos x ≤ Real.cos (Real.pi / 2) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hp hx.2 hx.1
    rw [Real.cos_pi_div_two] at hcos
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hB.le hcos)]
    ring
  rw [splitIntegral hf 0 (Real.pi / 2) Real.pi, hleft, hright,
    cosSinIntegral B hp, cosSinIntegral (-B) hp',
    Real.cos_zero, Real.cos_pi_div_two, Real.cos_pi]
  ring

/-- Theorem 1(b)(iii) exact pure-dipole integral and `3/2` amplification bound:
for `B_r(θ) = B₀ cos θ` (`B₀ > 0`), `Φ_tot(0) = 2π R_*² B₀` and
`m_z(0) = (2π R_*³ / μ₀) B₀ = (R_* / μ₀) Φ_tot(0)`, so any conserved-flux state with
`|m(t)| ≤ (3 R_* / (2 μ₀)) Φ_tot(0)` satisfies `|m(t)| ≤ (3 / 2) m_z(0)`. -/
theorem pure_dipole_exact_and_three_halves {μ₀ Rstar B0 : ℝ}
    (hμ : 0 < μ₀) (hR : 0 < Rstar) (hB0 : 0 < B0) :
    axisymUnsignedFlux Rstar (fun θ => B0 * Real.cos θ) = 2 * Real.pi * Rstar ^ 2 * B0 ∧
    axisymNetFlux Rstar (fun θ => B0 * Real.cos θ) = 0 ∧
    axisymDipoleZ μ₀ Rstar (fun θ => B0 * Real.cos θ) =
      (Rstar / μ₀) * axisymUnsignedFlux Rstar (fun θ => B0 * Real.cos θ) ∧
    (∀ m_t : ℝ, m_t ≤ (3 * Rstar / (2 * μ₀)) * axisymUnsignedFlux Rstar (fun θ => B0 * Real.cos θ) →
      m_t ≤ (3 / 2 : ℝ) * axisymDipoleZ μ₀ Rstar (fun θ => B0 * Real.cos θ)) := by
  have hnet : (∫ θ in (0 : ℝ)..Real.pi, B0 * Real.cos θ * Real.sin θ) = 0 := by
    rw [cosSinIntegral B0 Real.pi_pos.le, Real.cos_pi, Real.cos_zero]
    ring
  have habs := absCosSinIntegral hB0
  have hdip := cosSqSinIntegral B0
  unfold axisymUnsignedFlux axisymNetFlux axisymDipoleZ
  rw [habs, hnet, hdip]
  refine ⟨rfl, mul_zero _, ?_, ?_⟩
  · field_simp <;> ring
  · intro m_t hm
    apply hm.trans_eq
    field_simp <;> ring

private noncomputable def polarField (c x : ℝ) : ℝ :=
  max 0 (Real.cos x - c) - max 0 (-Real.cos x - c)

private lemma polarContinuous (c : ℝ) : Continuous (polarField c) := by
  unfold polarField
  fun_prop

private lemma polarNetZero (c : ℝ) :
    (∫ x in (0 : ℝ)..Real.pi, polarField c x * Real.sin x) = 0 := by
  let f : ℝ → ℝ := fun x => polarField c x * Real.sin x
  have hodd : ∀ x, f (Real.pi - x) = -f x := by
    intro x
    simp only [f, polarField, Real.cos_pi_sub, Real.sin_pi_sub, neg_neg]
    ring
  have hrefl : (∫ x in (0 : ℝ)..Real.pi, f (Real.pi - x)) =
      ∫ x in (0 : ℝ)..Real.pi, f x := by
    rw [intervalIntegral.integral_comp_sub_left]
    simp
  simp_rw [hodd] at hrefl
  rw [intervalIntegral.integral_neg] at hrefl
  change (∫ x in (0 : ℝ)..Real.pi, f x) = 0
  linarith only [hrefl]

private lemma polarLower {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    Real.cos x - c ≤ |polarField c x| := by
  by_cases h : c ≤ Real.cos x
  · have hneg : -Real.cos x - c ≤ 0 := by linarith
    rw [polarField, max_eq_right (sub_nonneg.mpr h), max_eq_left hneg,
      sub_zero, abs_of_nonneg (sub_nonneg.mpr h)]
  · exact (sub_nonpos.mpr (le_of_not_ge h)).trans (abs_nonneg _)

private lemma polarPositive {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) :
    0 < ∫ x in (0 : ℝ)..Real.pi, |polarField c x| * Real.sin x := by
  have hci : c ∈ Icc (Real.cos Real.pi) (Real.cos 0) := by
    rw [Real.cos_pi, Real.cos_zero]
    constructor <;> linarith
  obtain ⟨d, hd, hcd⟩ :=
    intermediate_value_Icc' Real.pi_pos.le Real.continuous_cos.continuousOn hci
  let f : ℝ → ℝ := fun x => |polarField c x| * Real.sin x
  have hf : Continuous f := (polarContinuous c).abs.mul Real.continuous_sin
  let g : ℝ → ℝ := fun x => (Real.cos x - c) * Real.sin x
  have hg : Continuous g := by
    unfold g
    fun_prop
  have hdg : ∀ x ∈ Icc (0 : ℝ) d,
      HasDerivAt (fun t => (-1 / 2 : ℝ) * Real.cos t ^ 2 + c * Real.cos t)
        (g x) x := by
    intro x _
    convert (((surfaceSquareDeriv (Real.hasDerivAt_cos x)).const_mul (-1 / 2 : ℝ)).add
      ((Real.hasDerivAt_cos x).const_mul c)) using 1 <;>
      norm_num [g] <;> ring
  have hgi : 0 < ∫ x in (0 : ℝ)..d, g x := by
    rw [segmentFTC hd.1 hg.continuousOn hdg, hcd, Real.cos_zero]
    have hp : 0 < (1 - c) ^ 2 := pow_pos (sub_pos.mpr hc1) 2
    nlinarith only [hp]
  have hle : (∫ x in (0 : ℝ)..d, g x) ≤ ∫ x in (0 : ℝ)..d, f x := by
    apply segmentMono hd.1 hg.continuousOn hf.continuousOn
    intro x hx
    exact mul_le_mul_of_nonneg_right (polarLower hc x)
      (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (hx.2.trans hd.2))
  have htail : 0 ≤ ∫ x in d..Real.pi, f x := by
    apply intervalIntegral.integral_nonneg hd.2
    intro x hx
    exact mul_nonneg (abs_nonneg _)
      (Real.sin_nonneg_of_nonneg_of_le_pi (hd.1.trans hx.1) hx.2)
  change 0 < ∫ x in (0 : ℝ)..Real.pi, f x
  rw [splitIntegral hf 0 d Real.pi]
  exact add_pos_of_pos_of_nonneg (hgi.trans_le hle) htail

private lemma polarPointwise {c a : ℝ} (hc : 0 ≤ c) (ha : a ≤ c) (x : ℝ) :
    a * |polarField c x| ≤ polarField c x * Real.cos x := by
  unfold polarField
  by_cases hp : c ≤ Real.cos x
  · have hn : -Real.cos x - c ≤ 0 := by linarith
    have hpos := sub_nonneg.mpr hp
    rw [max_eq_right hpos, max_eq_left hn, sub_zero, abs_of_nonneg hpos]
    rw [mul_comm a]
    exact mul_le_mul_of_nonneg_left (ha.trans hp) hpos
  have hp' : Real.cos x - c ≤ 0 := by linarith
  rw [max_eq_left hp']
  by_cases hn : c ≤ -Real.cos x
  · have hpos := sub_nonneg.mpr hn
    rw [max_eq_right hpos, zero_sub, abs_neg, abs_of_nonneg hpos]
    have h := mul_le_mul_of_nonneg_right (ha.trans hn) hpos
    linarith only [h]
  · have hn' : -Real.cos x - c ≤ 0 := by linarith
    rw [max_eq_left hn']
    simp

/-- Theorem 1(b)(iii) kinematic sharpness of the `3/2` dipole ceiling:
for every `ε > 0`, there exists a smooth (continuous) axisymmetric zero-net-flux distribution
`B_r` on `[0, π]` with `Φ_tot > 0` achieving `m_z ≥ (1 - ε) (3 R_* / (2 μ₀)) Φ_tot`. -/
theorem three_halves_kinematically_sharp {μ₀ Rstar ε : ℝ}
    (hμ : 0 < μ₀) (hR : 0 < Rstar) (hε : 0 < ε) :
    ∃ Br : ℝ → ℝ,
      Continuous Br ∧
      axisymNetFlux Rstar Br = 0 ∧
      0 < axisymUnsignedFlux Rstar Br ∧
      (1 - ε) * ((3 * Rstar / (2 * μ₀)) * axisymUnsignedFlux Rstar Br) ≤
        axisymDipoleZ μ₀ Rstar Br := by
  let c : ℝ := max 0 (1 - ε)
  have hc : 0 ≤ c := le_max_left _ _
  have hce : 1 - ε ≤ c := le_max_right _ _
  have hc1 : c < 1 := max_lt (by norm_num) (by linarith)
  have hBr := polarContinuous c
  refine ⟨polarField c, hBr, ?_, ?_, ?_⟩
  · unfold axisymNetFlux
    rw [polarNetZero c, mul_zero]
  · unfold axisymUnsignedFlux
    exact mul_pos (by positivity) (polarPositive hc hc1)
  · have hf : Continuous (fun x : ℝ =>
        (1 - ε) * (|polarField c x| * Real.sin x)) :=
      continuous_const.mul (hBr.abs.mul Real.continuous_sin)
    have hg : Continuous (fun x : ℝ =>
        polarField c x * Real.cos x * Real.sin x) :=
      (hBr.mul Real.continuous_cos).mul Real.continuous_sin
    have hcomp :
        (∫ x in (0 : ℝ)..Real.pi, (1 - ε) * (|polarField c x| * Real.sin x)) ≤
          ∫ x in (0 : ℝ)..Real.pi, polarField c x * Real.cos x * Real.sin x := by
      apply segmentMono Real.pi_pos.le hf.continuousOn hg.continuousOn
      intro x hx
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (polarPointwise hc hce x)
        (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)
    rw [intervalIntegral.integral_const_mul] at hcomp
    have hk : 0 ≤ (3 * Rstar / (2 * μ₀)) * (2 * Real.pi * Rstar ^ 2) := by
      positivity
    have hh := mul_le_mul_of_nonneg_left hcomp hk
    unfold axisymUnsignedFlux axisymDipoleZ
    linarith only [hh]

private lemma segmentAbsBound {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (h : ∀ x ∈ Icc a b, |f x| ≤ g x) :
    |∫ x in a..b, f x| ≤ ∫ x in a..b, g x := by
  rw [abs_le]
  constructor
  · rw [← intervalIntegral.integral_neg]
    exact segmentMono hab hg.neg hf (fun x hx => (abs_le.mp (h x hx)).1)
  · exact segmentMono hab hf hg (fun x hx => (abs_le.mp (h x hx)).2)

private lemma modalWeightDeriv (lamK T t : ℝ) :
    HasDerivAt (fun r => Real.exp (lamK * r - lamK * T))
      (lamK * Real.exp (lamK * t - lamK * T)) t := by
  convert (((hasDerivAt_id' t).const_mul lamK).sub_const (lamK * T)).exp
    using 1 <;> norm_num <;> ring

private lemma modalWeightIntegral {T lamK : ℝ} (hT : 0 ≤ T) (hlam : 0 < lamK) :
    (∫ t in (0 : ℝ)..T, Real.exp (lamK * t - lamK * T) ^ 2) =
      (1 - Real.exp (-2 * lamK * T)) / (2 * lamK) := by
  let w : ℝ → ℝ := fun t => Real.exp (lamK * t - lamK * T)
  have hw : Continuous w := by
    unfold w
    fun_prop
  have hwd : ∀ t, HasDerivAt w (lamK * w t) t :=
    fun t => modalWeightDeriv lamK T t
  have hd : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivAt (fun r => w r ^ 2 / (2 * lamK)) (w t ^ 2) t := by
    intro t _
    convert (surfaceSquareDeriv (hwd t)).div_const (2 * lamK) using 1 <;>
      norm_num <;> field_simp <;> ring
  have hwT : w T = 1 := by simp [w]
  have hw0 : w 0 ^ 2 = Real.exp (-2 * lamK * T) := by
    dsimp [w]
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  change (∫ t in (0 : ℝ)..T, w t ^ 2) = _
  rw [segmentFTC (f := fun t => w t ^ 2) hT (hw.pow 2).continuousOn hd, hwT, hw0]
  ring

private lemma modalEnergyIntegral {T : ℝ} {E Q : ℝ → ℝ}
    (hT : 0 ≤ T)
    (hE_cont : ContinuousOn E (Icc 0 T))
    (hE_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ E t)
    (hE_deriv : ∀ t ∈ Icc 0 T, HasDerivAt E (-Q t) t)
    (hQ_cont : ContinuousOn Q (Icc 0 T))
    (hQ_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ Q t) :
    (∫ t in (0 : ℝ)..T, Real.sqrt (Q t * E t) ^ 2) =
      (E 0 ^ 2 - E T ^ 2) / 2 := by
  have hd : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivAt (fun r => -(E r ^ 2) / 2) (Q t * E t) t := by
    intro t ht
    convert ((surfaceSquareDeriv (hE_deriv t ht)).neg.div_const 2) using 1 <;>
      norm_num <;> ring
  calc
    _ = ∫ t in (0 : ℝ)..T, Q t * E t := by
      apply segmentCongr hT
      intro t ht
      exact Real.sq_sqrt (mul_nonneg (hQ_nonneg t ht) (hE_nonneg t ht))
    _ = _ := by
      rw [segmentFTC (f := fun t => Q t * E t) hT (hQ_cont.mul hE_cont) hd]
      ring

private lemma modalForcingIntegral {T lamK Mk : ℝ} {ak ak' E Q : ℝ → ℝ}
    (hT : 0 ≤ T)
    (ha_cont : ContinuousOn ak (Icc 0 T))
    (ha_deriv : ∀ t ∈ Icc 0 T, HasDerivAt ak (ak' t) t)
    (ha'_cont : ContinuousOn ak' (Icc 0 T))
    (hE_cont : ContinuousOn E (Icc 0 T))
    (hQ_cont : ContinuousOn Q (Icc 0 T))
    (hforcing : ∀ t ∈ Icc 0 T, |ak' t + lamK * ak t| ≤ Mk * Real.sqrt (Q t * E t)) :
    |ak T - Real.exp (-lamK * T) * ak 0| ≤
      Mk * (∫ t in (0 : ℝ)..T, Real.exp (lamK * t - lamK * T) *
        Real.sqrt (Q t * E t)) := by
  let w : ℝ → ℝ := fun t => Real.exp (lamK * t - lamK * T)
  let g : ℝ → ℝ := fun t => Real.sqrt (Q t * E t)
  let f : ℝ → ℝ := fun t => w t * (ak' t + lamK * ak t)
  have hw : ContinuousOn w (Icc 0 T) := by
    unfold w
    fun_prop
  have hg : ContinuousOn g (Icc 0 T) :=
    Real.continuous_sqrt.comp_continuousOn (hQ_cont.mul hE_cont)
  have hl : ContinuousOn (fun _ : ℝ => lamK) (Icc 0 T) := continuousOn_const
  have hm : ContinuousOn (fun _ : ℝ => Mk) (Icc 0 T) := continuousOn_const
  have hf : ContinuousOn f (Icc 0 T) := hw.mul (ha'_cont.add (hl.mul ha_cont))
  have hwd : ∀ t, HasDerivAt w (lamK * w t) t :=
    fun t => modalWeightDeriv lamK T t
  have hd : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivAt (fun r => w r * ak r) (f t) t := by
    intro t ht
    convert (hwd t).mul (ha_deriv t ht) using 1 <;>
      norm_num [f] <;> ring
  have hwT : w T = 1 := by simp [w]
  have hw0 : w 0 = Real.exp (-lamK * T) := by simp [w, neg_mul]
  have hbal : (∫ t in (0 : ℝ)..T, f t) =
      ak T - Real.exp (-lamK * T) * ak 0 := by
    rw [segmentFTC hT hf hd, hwT, hw0, one_mul]
  have hpt : ∀ t ∈ Icc (0 : ℝ) T, |f t| ≤ Mk * (w t * g t) := by
    intro t ht
    have hwp : 0 ≤ w t := (Real.exp_pos _).le
    change |w t * (ak' t + lamK * ak t)| ≤ _
    rw [abs_mul, abs_of_nonneg hwp]
    calc
      _ ≤ w t * (Mk * g t) :=
        mul_le_mul_of_nonneg_left (hforcing t ht) hwp
      _ = _ := by ring
  rw [← hbal]
  calc
    |∫ t in (0 : ℝ)..T, f t| ≤ ∫ t in (0 : ℝ)..T, Mk * (w t * g t) :=
      segmentAbsBound hT hf (hm.mul (hw.mul hg)) hpt
    _ = _ := by
      rw [intervalIntegral.integral_const_mul]

private lemma modalCauchyBound {T lamK : ℝ} {E Q : ℝ → ℝ}
    (hT : 0 ≤ T) (hlam : 0 < lamK)
    (hE_cont : ContinuousOn E (Icc 0 T))
    (hE_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ E t)
    (hE_deriv : ∀ t ∈ Icc 0 T, HasDerivAt E (-Q t) t)
    (hQ_cont : ContinuousOn Q (Icc 0 T))
    (hQ_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ Q t) :
    0 ≤ E 0 ^ 2 - E T ^ 2 ∧
    (∫ t in (0 : ℝ)..T, Real.exp (lamK * t - lamK * T) * Real.sqrt (Q t * E t)) ≤
      Real.sqrt ((1 - Real.exp (-2 * lamK * T)) / (4 * lamK)) *
        Real.sqrt (E 0 ^ 2 - E T ^ 2) := by
  let w : ℝ → ℝ := fun t => Real.exp (lamK * t - lamK * T)
  let g : ℝ → ℝ := fun t => Real.sqrt (Q t * E t)
  have hw : ContinuousOn w (Icc 0 T) := by
    unfold w
    fun_prop
  have hg : ContinuousOn g (Icc 0 T) :=
    Real.continuous_sqrt.comp_continuousOn (hQ_cont.mul hE_cont)
  have hwi : (∫ t in (0 : ℝ)..T, w t ^ 2) =
      (1 - Real.exp (-2 * lamK * T)) / (2 * lamK) :=
    modalWeightIntegral hT hlam
  have hgi : (∫ t in (0 : ℝ)..T, g t ^ 2) = (E 0 ^ 2 - E T ^ 2) / 2 :=
    modalEnergyIntegral hT hE_cont hE_nonneg hE_deriv hQ_cont hQ_nonneg
  have hD : 0 ≤ E 0 ^ 2 - E T ^ 2 := by
    have h : 0 ≤ ∫ t in (0 : ℝ)..T, g t ^ 2 :=
      intervalIntegral.integral_nonneg hT (fun t _ => sq_nonneg (g t))
    rw [hgi] at h
    linarith only [h]
  have hN : 0 ≤ 1 - Real.exp (-2 * lamK * T) := by
    apply sub_nonneg.mpr
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    linarith only [mul_nonneg hlam.le hT]
  have hP : 0 ≤ (1 - Real.exp (-2 * lamK * T)) / (4 * lamK) :=
    div_nonneg hN (by positivity)
  have hcs := Lemma21.intervalIntegral_cauchy_schwarz hT hw hg
  rw [hwi, hgi] at hcs
  refine ⟨hD, ?_⟩
  change (∫ t in (0 : ℝ)..T, w t * g t) ≤ _
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt hP, Real.sq_sqrt hD]
  apply hcs.trans_eq
  field_simp <;> ring

private lemma modalDissipationFloor {lamK T Mk d D : ℝ}
    (hlam : 0 < lamK) (hMk : 0 < Mk) (hT : 0 < T) (hD : 0 ≤ D)
    (hbound : |d| ≤ Mk * Real.sqrt ((1 - Real.exp (-2 * lamK * T)) / (4 * lamK)) *
      Real.sqrt D) :
    4 * lamK * d ^ 2 / (Mk ^ 2 * (1 - Real.exp (-2 * lamK * T))) ≤ D := by
  have hN : 0 < 1 - Real.exp (-2 * lamK * T) := by
    apply sub_pos.mpr
    rw [← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    linarith only [mul_pos hlam hT]
  have hP : 0 ≤ (1 - Real.exp (-2 * lamK * T)) / (4 * lamK) :=
    div_nonneg hN.le (by positivity)
  have hs := pow_le_pow_left₀ (abs_nonneg d) hbound 2
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hP, Real.sq_sqrt hD] at hs
  apply (div_le_iff₀ (mul_pos (pow_pos hMk 2) hN)).mpr
  calc
    4 * lamK * d ^ 2 ≤
        4 * lamK * (Mk ^ 2 * ((1 - Real.exp (-2 * lamK * T)) / (4 * lamK)) * D) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = D * (Mk ^ 2 * (1 - Real.exp (-2 * lamK * T))) := by
      field_simp <;> ring

/-- Theorem 1(c) finite-`η` space--time Ohmic mode-growth floor (Eq. 3.5) without any `L^∞(B)`
bound: if `a_k' + λ_k a_k` obeys the spatial Cauchy--Schwarz bound `|a_k' + λ_k a_k| ≤ M_k √(Q E)`
with `E' = -Q ≤ 0`, then
`|a_k(T) - e^{-λ_k T} a_k(0)| ≤ M_k √((1 - e^{-2 λ_k T}) / (4 λ_k)) √(E(0)² - E(T)²)`.
Moreover, when `M_k = 0` (`χ ≡ 0`), `a_k(T) = e^{-λ_k T} a_k(0)`, and when `M_k > 0` and `T > 0`,
any modal departure `Δa = |a_k(T) - e^{-λ_k T} a_k(0)|` enforces the positive dissipation floor. -/
theorem finite_eta_modal_floor {T lamK Mk : ℝ} {ak ak' E Q : ℝ → ℝ}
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
  have hf := modalForcingIntegral hT ha_cont ha_deriv ha'_cont hE_cont hQ_cont hforcing
  obtain ⟨hD, hcs⟩ := modalCauchyBound hT hlam hE_cont hE_nonneg hE_deriv
    hQ_cont hQ_nonneg
  have hbound : |ak T - Real.exp (-lamK * T) * ak 0| ≤
      modalGrowthRHS Mk lamK T (E 0) (E T) := by
    unfold modalGrowthRHS
    rw [mul_assoc]
    exact hf.trans (mul_le_mul_of_nonneg_left hcs hMk)
  refine ⟨hbound, ?_, ?_⟩
  · intro hz
    have h := hbound
    rw [modalGrowthRHS, hz, zero_mul, zero_mul] at h
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
  · intro hM hTp
    exact modalDissipationFloor hlam hM hTp hD hbound

end HallOhmCrustLaw.Theorem1
