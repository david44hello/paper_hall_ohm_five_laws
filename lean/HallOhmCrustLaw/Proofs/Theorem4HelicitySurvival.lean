module

public import HallOhmCrustLaw.Defs
public import HallOhmCrustLaw.Proofs.Lemma21EnergyGap
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib

@[expose] public section

noncomputable section

namespace HallOhmCrustLaw.Theorem4

open MeasureTheory Set Filter Topology

set_option maxHeartbeats 1600000

private lemma le_of_square {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  by_contra! hab
  have hp := mul_pos (sub_pos.mpr hab) (show 0 < a + b by linarith)
  nlinarith

private lemma lt_of_square {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) :
    a < b := by
  by_contra! hab
  have hp := mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ a + b by linarith)
  nlinarith

private lemma rise {a b : ℝ} {f : ℝ → ℝ} {S : Finset ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ∉ S → ∃ d : ℝ, HasDerivAt f d x ∧ 0 ≤ d) :
    f a ≤ f b := by
  classical
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    have hm : MonotoneOn f (Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hf
      · rw [interior_Icc]
        intro x hx
        obtain ⟨d, hd', _⟩ := hd x hx (by simp)
        exact hd'.differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro x hx
        obtain ⟨d, hd', hdn⟩ := hd x hx (by simp)
        rw [hd'.deriv]
        exact hdn
    exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  | @insert m S hm ih =>
    by_cases hi : m ∈ Ioo a b
    · have hleft : f a ≤ f m := by
        apply ih hi.1.le (hf.mono (Icc_subset_Icc le_rfl hi.2.le))
        intro x hx hxS
        exact hd x ⟨hx.1, hx.2.trans hi.2⟩
          (by simp [hx.2.ne, hxS])
      have hright : f m ≤ f b := by
        apply ih hi.2.le (hf.mono (Icc_subset_Icc hi.1.le le_rfl))
        intro x hx hxS
        exact hd x ⟨hi.1.trans hx.1, hx.2⟩
          (by simp [hx.1.ne', hxS])
      exact hleft.trans hright
    · apply ih hab hf
      intro x hx hxS
      have hne : x ≠ m := by
        intro he
        subst x
        exact hi hx
      exact hd x hx (by simp [hne, hxS])

private lemma monotoneOn_of_deriv_nonneg_finset {a b : ℝ} {f f' : ℝ → ℝ}
    {S : Finset ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ∉ S → HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Ioo a b, x ∉ S → 0 ≤ f' x) :
    MonotoneOn f (Icc a b) := by
  intro x hx y hy hxy
  apply rise (S := S) hxy (hf.mono (Icc_subset_Icc hx.1 hy.2))
  intro z hz hzS
  have hz' : z ∈ Ioo a b :=
    ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩
  exact ⟨f' z, hd z hz' hzS, hnn z hz' hzS⟩

private lemma weighted_rise {T : ℝ} {g : ℝ → ℝ} {S : Finset ℝ}
    (hT : 0 ≤ T) (hg : ContinuousOn g (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, s ∉ S →
      ∃ d : ℝ, HasDerivAt g d s ∧ 0 ≤ d + 2 * g s) :
    Real.exp (-2 * T) * g 0 ≤ g T := by
  let F : ℝ → ℝ := fun s => Real.exp (2 * (s - T)) * g s
  have hF : ContinuousOn F (Icc 0 T) := by
    exact (show Continuous (fun s : ℝ => Real.exp (2 * (s - T))) by
      fun_prop).continuousOn.mul hg
  have hle : F 0 ≤ F T := by
    apply rise (S := S) hT hF
    intro s hs hsS
    obtain ⟨d, hd', hn⟩ := hd s hs hsS
    have he : HasDerivAt (fun t : ℝ => Real.exp (2 * (t - T)))
        (Real.exp (2 * (s - T)) * 2) s := by
      convert (((hasDerivAt_id' s).sub_const T).const_mul 2).exp using 1 <;> ring
    refine ⟨_, he.mul hd', ?_⟩
    nlinarith only [mul_nonneg (Real.exp_pos (2 * (s - T))).le hn]
  simpa [F, show (2 : ℝ) * (0 - T) = -2 * T by ring] using hle

theorem unconstrained_survival_floor {χ₀ τ : ℝ} {y h q h' : ℝ → ℝ}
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
    (hh'_ge : ∀ s ∈ Icc 0 τ, -Real.sqrt (2 * q s * y s) ≤ h' s) :
    unconstrainedFloor χ₀ τ ≤ y τ := by
  have hden : 0 < 1 + τ := by linarith
  have hyT := hy_nonneg τ ⟨hτ0, le_rfl⟩
  unfold unconstrainedFloor
  rw [div_le_iff₀ hden]
  by_cases hsmall : χ₀ ≤ y τ
  · nlinarith [Real.sqrt_nonneg (τ * (1 + τ - χ₀ ^ 2)),
      mul_nonneg hτ0 hyT]
  have hk : 0 < χ₀ - y τ := sub_pos.mpr (lt_of_not_ge hsmall)
  have ht : 0 < τ := by
    rcases hτ0.eq_or_lt with he | he
    · subst τ
      rw [hy_zero] at hk
      linarith
    · exact he
  let k := χ₀ - y τ
  let F : ℝ → ℝ := fun s => 2 * k * τ * h s - τ ^ 2 * y s ^ 2 + k ^ 2 * s
  have hF : ContinuousOn F (Icc 0 τ) := by
    exact ((continuousOn_const.mul hh_cont).sub
      (continuousOn_const.mul (hy_cont.pow 2))).add
      (continuousOn_const.mul continuousOn_id)
  have hcomp : F 0 ≤ F τ := by
    apply rise (S := ∅) hτ0 hF
    intro s hs _
    have hs' : s ∈ Icc 0 τ := ⟨hs.1.le, hs.2.le⟩
    have hd : HasDerivAt F
        (2 * k * τ * h' s + 2 * τ ^ 2 * q s * y s + k ^ 2) s := by
      unfold F
      convert (((hh_deriv s hs').const_mul (2 * k * τ)).sub
        (((hy_deriv s hs').pow 2).const_mul (τ ^ 2))).add
        ((hasDerivAt_id' s).const_mul (k ^ 2)) using 1 <;> ring
    refine ⟨_, hd, ?_⟩
    have hq := hq_nonneg s hs'
    have hy := hy_nonneg s hs'
    have hw := Real.sq_sqrt (show 0 ≤ 2 * q s * y s by positivity)
    have hk' : 0 < k := hk
    have hb := mul_le_mul_of_nonneg_left (hh'_ge s hs')
      (show 0 ≤ 2 * k * τ by positivity)
    have hw' : τ ^ 2 * (Real.sqrt (2 * q s * y s)) ^ 2 =
        τ ^ 2 * (2 * q s * y s) := by rw [hw]
    nlinarith only [hb, hw', sq_nonneg (k - τ * Real.sqrt (2 * q s * y s))]
  dsimp [F] at hcomp
  rw [hy_zero, hh_zero] at hcomp
  have hk' : 0 < k := hk
  have hb := mul_le_mul_of_nonneg_left (hh_le_y τ ⟨hτ0, le_rfl⟩)
    (show 0 ≤ 2 * k * τ by positivity)
  have hquad : (χ₀ - y τ) ^ 2 ≤ τ * (1 - y τ ^ 2) := by
    apply le_of_mul_le_mul_left _ ht
    dsimp [k] at hcomp hb
    nlinarith only [hcomp, hb]
  have hD : 0 ≤ τ * (1 + τ - χ₀ ^ 2) := by
    apply mul_nonneg hτ0
    nlinarith [mul_nonneg hχ0 (sub_nonneg.mpr hχ1)]
  have hsquare : (χ₀ - (1 + τ) * y τ) ^ 2 ≤
      (Real.sqrt (τ * (1 + τ - χ₀ ^ 2))) ^ 2 := by
    rw [Real.sq_sqrt hD]
    nlinarith only [mul_le_mul_of_nonneg_left hquad hden.le]
  have hres := le_of_square (Real.sqrt_nonneg _) hsquare
  linarith

private def wSlope (c y : ℝ) : ℝ :=
  if y ≤ c then y / (2 * c) else 1 - c / (2 * y)

private lemma w_join {c : ℝ} (hc : 0 < c) :
    barrierW c c = c / 4 := by
  simp only [barrierW, if_pos le_rfl]
  field_simp
  <;> ring

private lemma w_right {c y : ℝ} (hc : 0 < c) (hy : c ≤ y) :
    barrierW c y = y - (c / 2) * Real.log (y / c) - (3 / 4 : ℝ) * c := by
  rcases hy.eq_or_lt with he | he
  · subst y
    rw [w_join hc, div_self hc.ne', Real.log_one]
    ring
  · exact if_neg (not_le.mpr he)

private lemma w_deriv {c : ℝ} (hc : 0 < c) (y : ℝ) :
    HasDerivAt (barrierW c) (wSlope c y) y := by
  let L : ℝ → ℝ := fun x => x ^ 2 / (4 * c)
  let R : ℝ → ℝ := fun x => x - (c / 2) * Real.log (x / c) - (3 / 4 : ℝ) * c
  have hL : HasDerivAt L (y / (2 * c)) y := by
    unfold L
    convert ((hasDerivAt_id' y).pow 2).div_const (4 * c) using 1
    <;> field_simp <;> ring
  have hR (hy : 0 < y) : HasDerivAt R (1 - c / (2 * y)) y := by
    have hl := ((hasDerivAt_id' y).div_const c).log
      (show y / c ≠ 0 by positivity)
    unfold R
    convert ((hasDerivAt_id' y).sub (hl.const_mul (c / 2))).sub_const
      ((3 / 4 : ℝ) * c) using 1 <;> field_simp <;> ring
  rcases lt_trichotomy y c with hy | hy | hy
  · rw [wSlope, if_pos hy.le]
    apply hL.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hy] with x hx
    exact if_pos (le_of_lt hx)
  · subst y
    rw [wSlope, if_pos le_rfl]
    have he : 1 - c / (2 * c) = c / (2 * c) := by
      field_simp
      <;> ring
    have hleft : HasDerivWithinAt (barrierW c) (c / (2 * c)) (Iic c) c := by
      apply hL.hasDerivWithinAt.congr
      · intro x hx
        exact if_pos (show x ≤ c from hx)
      · exact if_pos le_rfl
    have hright : HasDerivWithinAt (barrierW c) (c / (2 * c)) (Ici c) c := by
      have hr := hR hc
      rw [he] at hr
      apply hr.hasDerivWithinAt.congr
      · intro x hx
        exact w_right hc hx
      · exact w_right hc le_rfl
    have hu : Iic c ∪ Ici c = (univ : Set ℝ) := by
      ext x
      simp only [mem_union, mem_Iic, mem_Ici, mem_univ, iff_true]
      exact le_total x c
    have h := hleft.union hright
    rw [hu, hasDerivWithinAt_univ] at h
    exact h
  · rw [wSlope, if_neg (not_le.mpr hy)]
    apply (hR (hc.trans hy)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hy] with x hx
    exact w_right hc (le_of_lt hx)

private lemma w_lyapunov {c y u : ℝ} (hc : 0 < c) (hy : 0 < y) (hu : 1 ≤ u) :
    0 ≤ 2 * y * (wSlope c y * u ^ 2 - u) + c := by
  unfold wSlope
  split_ifs with h
  · have he : 2 * y * (y / (2 * c) * u ^ 2 - u) + c =
        (u * y - c) ^ 2 / c := by
      field_simp
      <;> ring
    rw [he]
    positivity
  · have hcy := lt_of_not_ge h
    have h1 : 0 ≤ u - 1 := by linarith
    have h2 : 0 ≤ (2 * y - c) * u - c := by
      nlinarith [mul_nonneg (show 0 ≤ 2 * y - c by linarith) h1]
    have he : 2 * y * ((1 - c / (2 * y)) * u ^ 2 - u) + c =
        (u - 1) * ((2 * y - c) * u - c) := by
      field_simp
      <;> ring
    rw [he]
    exact mul_nonneg h1 h2

private lemma g_strict {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (barrierG c) (Ici (0 : ℝ)) := by
  have hd (y : ℝ) : HasDerivAt (barrierG c) (1 - wSlope c y) y := by
    exact (hasDerivAt_id' y).sub (w_deriv hc y)
  apply strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
  · intro x _
    exact (hd x).continuousAt.continuousWithinAt
  · rw [interior_Ici]
    intro x hx
    change 0 < x at hx
    rw [(hd x).deriv]
    unfold wSlope
    split_ifs with h
    · have hl : x / (2 * c) < 1 := by
        rw [div_lt_iff₀ (by positivity : 0 < 2 * c)]
        linarith
      linarith
    · have hp : 0 < c / (2 * x) := by positivity
      linarith

theorem barrierW_c1_and_lyapunov_ineq {c : ℝ} (hc : 0 < c) :
    barrierW c c = c / 4 ∧
    (∀ y > 0, HasDerivAt (barrierW c) (if y ≤ c then y / (2 * c) else 1 - c / (2 * y)) y) ∧
    (∀ y > 0, ∀ u : ℝ, 1 ≤ u →
      0 ≤ 2 * y * ((if y ≤ c then y / (2 * c) else 1 - c / (2 * y)) * u ^ 2 - u) + c) ∧
    barrierG c 0 = 0 ∧
    StrictMonoOn (barrierG c) (Ici (0 : ℝ)) := by
  refine ⟨w_join hc, fun y _ => w_deriv hc y, ?_, ?_, g_strict hc⟩
  · intro y hy u hu
    exact w_lyapunov hc hy hu
  · simp [barrierG, barrierW, hc.le]

private def rootCore (s : ℝ) : ℝ :=
  1 - 2 * s - Real.sqrt (1 - 4 * s)

private lemma rootCore_formula {s : ℝ} (hs : s ≤ 1 / 4) :
    rootCore s = (1 - Real.sqrt (1 - 4 * s)) ^ 2 / 2 := by
  unfold rootCore
  nlinarith [Real.sq_sqrt (show 0 ≤ 1 - 4 * s by linarith)]

private lemma rootCore_mono :
    StrictMonoOn rootCore (Icc (0 : ℝ) (1 / 4)) := by
  intro a ha b hb hab
  have h1 : Real.sqrt (1 - 4 * b) < Real.sqrt (1 - 4 * a) := by
    apply Real.sqrt_lt_sqrt
    · linarith [hb.2]
    · linarith
  have h2 : Real.sqrt (1 - 4 * a) ≤ 1 := by
    apply le_of_square (by norm_num : (0 : ℝ) ≤ 1)
    rw [Real.sq_sqrt (by linarith [ha.2] : 0 ≤ 1 - 4 * a)]
    linarith [ha.1]
  rw [rootCore_formula ha.2, rootCore_formula hb.2]
  have hp := mul_pos (sub_pos.mpr h1)
    (show 0 < 2 - Real.sqrt (1 - 4 * a) - Real.sqrt (1 - 4 * b) by linarith)
  nlinarith

private lemma switch_data {χ : ℝ} (hχ : 1 / 2 < χ) (hχ' : χ < 1) :
    0 < tauSw χ ∧ tauSw χ < 1 / 4 ∧ rootCore (tauSw χ) = 1 - χ := by
  let r := Real.sqrt (2 * (1 - χ))
  have hr : r ^ 2 = 2 * (1 - χ) :=
    Real.sq_sqrt (by linarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 1 := lt_of_square (by norm_num) (by nlinarith)
  have hr2 : 1 - χ < r := by
    apply lt_of_square hr0
    nlinarith [mul_pos (show 0 < 1 - χ by linarith)
      (show 0 < 1 + χ by linarith)]
  have he : tauSw χ = (r - (1 - χ)) / 2 := rfl
  have hs : 1 - 4 * tauSw χ = (1 - r) ^ 2 := by
    rw [he]
    nlinarith
  have hp : 0 < 1 - r := by linarith
  refine ⟨by rw [he]; linarith, ?_, ?_⟩
  · nlinarith [sq_pos_of_pos hp]
  · unfold rootCore
    rw [hs, Real.sqrt_sq hp.le, he]
    ring

private lemma kill_data {χ : ℝ} (hχ : 1 / 2 < χ) (hχ' : χ < 1) :
    ∃ t : ℝ, 0 < t ∧ tauKill χ = t + 1 / 4 ∧
      Real.exp (-2 * t) = 2 * (1 - χ) := by
  let d := 2 * (1 - χ)
  have hd : 0 < d := by dsimp [d]; linarith
  have hd1 : d < 1 := by dsimp [d]; linarith
  have hinv : 1 < 1 / d := by
    rw [lt_div_iff₀ hd]
    linarith
  refine ⟨(1 / 2) * Real.log (1 / d), ?_, ?_, ?_⟩
  · exact mul_pos (by norm_num) (Real.log_pos hinv)
  · rw [tauKill, if_neg (not_le.mpr hχ)]
    dsimp [d]
    ring
  · rw [show -2 * ((1 / 2 : ℝ) * Real.log (1 / d)) =
        -Real.log (1 / d) by ring, Real.exp_neg,
        Real.exp_log (by positivity : 0 < 1 / d)]
    change (1 / d)⁻¹ = d
    simp

private lemma coupled_mono (τ : ℝ) :
    StrictMonoOn (coupledRootLHS τ) (Icc (0 : ℝ) (1 / 4)) := by
  intro a ha b hb hab
  have hc := rootCore_mono ha hb hab
  have hca : 0 ≤ rootCore a := by
    rw [rootCore_formula ha.2]
    positivity
  have he : Real.exp (-2 * (τ - a)) < Real.exp (-2 * (τ - b)) := by
    apply Real.exp_lt_exp.mpr
    linarith
  change Real.exp (-2 * (τ - a)) * rootCore a <
    Real.exp (-2 * (τ - b)) * rootCore b
  calc
    _ ≤ Real.exp (-2 * (τ - b)) * rootCore a :=
      mul_le_mul_of_nonneg_right he.le hca
    _ < _ := mul_lt_mul_of_pos_left hc (Real.exp_pos _)

theorem coupled_root_exists_unique {χ₀ τ : ℝ}
    (hχ_lo : 1 / 2 < χ₀) (hχ_hi : χ₀ < 1)
    (hτ_lo : tauSw χ₀ < τ) (hτ_hi : τ < tauKill χ₀) :
    ∃! sstar : ℝ, sstar ∈ Ioo (0 : ℝ) (min τ (1 / 4 : ℝ)) ∧
      coupledRootLHS τ sstar = 1 - χ₀ := by
  obtain ⟨hs0, hs1, hsw⟩ := switch_data hχ_lo hχ_hi
  let m := min τ (1 / 4 : ℝ)
  have hm : 0 < m := lt_min (hs0.trans hτ_lo) (by norm_num)
  have hm4 : m ≤ 1 / 4 := min_le_right _ _
  have hcont : ContinuousOn (coupledRootLHS τ) (Icc 0 m) := by
    unfold coupledRootLHS
    fun_prop
  have hzero : coupledRootLHS τ 0 < 1 - χ₀ := by
    simp [coupledRootLHS]
    <;> linarith
  have hend : 1 - χ₀ < coupledRootLHS τ m := by
    by_cases ht : τ ≤ 1 / 4
    · have he : m = τ := min_eq_left ht
      rw [he]
      have hmono := rootCore_mono ⟨hs0.le, hs1.le⟩
        ⟨(hs0.trans hτ_lo).le, ht⟩ hτ_lo
      rw [hsw] at hmono
      simpa [coupledRootLHS, rootCore] using hmono
    · have he : m = 1 / 4 := min_eq_right (le_of_not_ge ht)
      obtain ⟨t, ht0, hk, hexp⟩ := kill_data hχ_lo hχ_hi
      have hlt : Real.exp (-2 * t) < Real.exp (-2 * (τ - 1 / 4)) := by
        apply Real.exp_lt_exp.mpr
        rw [hk] at hτ_hi
        linarith
      rw [hexp] at hlt
      rw [he]
      unfold coupledRootLHS
      rw [show 1 - 2 * (1 / 4 : ℝ) - Real.sqrt (1 - 4 * (1 / 4 : ℝ)) =
        1 / 2 by norm_num]
      linarith only [hlt]
  obtain ⟨s, hs, he⟩ :=
    intermediate_value_Icc hm.le hcont
      (show 1 - χ₀ ∈ Icc (coupledRootLHS τ 0) (coupledRootLHS τ m) from
        ⟨hzero.le, hend.le⟩)
  have hs' : s ∈ Ioo 0 m := by
    constructor
    · exact lt_of_le_of_ne hs.1 (by
        intro h
        subst s
        linarith)
    · exact lt_of_le_of_ne hs.2 (by
        intro h
        subst s
        linarith)
  refine ⟨s, ⟨hs', he⟩, ?_⟩
  rintro z ⟨hz, hz'⟩
  apply (coupled_mono τ).injOn
  · exact ⟨hz.1.le, hz.2.le.trans hm4⟩
  · exact ⟨hs.1, hs.2.trans hm4⟩
  · exact hz'.trans he.symm

private lemma barrier_rate {c y q d : ℝ} (hc : 0 < c) (hy : 0 ≤ y)
    (hq : 2 * y ≤ q) (hd : |d| ≤ Real.sqrt (2 * q * y)) :
    0 ≤ d + wSlope c y * q + c := by
  have hq0 : 0 ≤ q := by linarith
  rcases hy.eq_or_lt with he | hy'
  · subst y
    simp only [mul_zero, Real.sqrt_zero, abs_nonpos_iff] at hd
    simp [hd, wSlope, hc.le]
    <;> exact hc.le
  let u := Real.sqrt (q / (2 * y))
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = q / (2 * y) := Real.sq_sqrt (by positivity)
  have hu : 1 ≤ u := by
    apply le_of_square hu0
    rw [hu2]
    rw [le_div_iff₀ (by positivity : 0 < 2 * y)]
    nlinarith
  have hqu : q = 2 * y * u ^ 2 := by
    rw [hu2]
    field_simp
  have hmag : Real.sqrt (2 * q * y) = 2 * y * u := by
    have he : 2 * q * y = (2 * y * u) ^ 2 := by
      rw [hqu]
      ring
    rw [he, Real.sqrt_sq (by positivity)]
  rw [hmag] at hd
  have hd' := (abs_le.mp hd).1
  have hw := w_lyapunov hc hy' hu
  rw [hqu]
  nlinarith only [hd', hw]

private lemma barrier_compare {χ T c : ℝ} (hT : 0 ≤ T)
    (p : AdmissibleScalarTraj χ T) (hc : 0 < c) :
    χ - barrierW c 1 - c * T ≤ barrierG c (p.y T) := by
  let F : ℝ → ℝ := fun s => p.h s - barrierW c (p.y s) + c * s
  have hwc : Continuous (barrierW c) :=
    continuous_iff_continuousAt.mpr (fun x => (w_deriv hc x).continuousAt)
  have hF : ContinuousOn F (Icc 0 T) := by
    exact (p.h_cont.sub (hwc.comp_continuousOn p.y_cont)).add
      (continuousOn_const.mul continuousOn_id)
  have hle : F 0 ≤ F T := by
    apply rise (S := p.breaks) hT hF
    intro s hs hsb
    have hy := p.y_deriv s hs hsb
    have hh := p.h_deriv s hs hsb
    have hw := (w_deriv hc (p.y s)).comp s hy
    have hd : HasDerivAt F
        (p.h' s + wSlope c (p.y s) * p.q s + c) s := by
      rw [show p.h' s + wSlope c (p.y s) * p.q s + c =
        p.h' s - wSlope c (p.y s) * (-p.q s) + c * 1 by ring]
      exact (hh.sub hw).add ((hasDerivAt_id' s).const_mul c)
    exact ⟨_, hd, barrier_rate hc (p.y_nonneg s ⟨hs.1.le, hs.2.le⟩)
      (p.q_ge s hs hsb) (p.h'_bound s hs hsb)⟩
  dsimp [F] at hle
  rw [p.h_zero, p.y_zero] at hle
  have hhy := (le_abs_self (p.h T)).trans (p.h_le_y T ⟨hT, le_rfl⟩)
  unfold barrierG
  linarith

private lemma barrier_identity {χ T s : ℝ} (hs0 : 0 ≤ s) (hs4 : s ≤ 1 / 4)
    (hsT : s ≤ T) (he : coupledRootLHS T s = 1 - χ) :
    barrierG (Real.exp (-2 * (T - s))) (coupledFloorAt T s) =
      χ - barrierW (Real.exp (-2 * (T - s))) 1 -
        Real.exp (-2 * (T - s)) * T := by
  let c := Real.exp (-2 * (T - s))
  let r := Real.sqrt (1 - 4 * s)
  have hc : 0 < c := Real.exp_pos _
  have hc1 : c ≤ 1 := by
    change Real.exp (-2 * (T - s)) ≤ 1
    rw [Real.exp_le_one_iff]
    linarith
  have hr : r ^ 2 = 1 - 4 * s := Real.sq_sqrt (by linarith)
  have hr1 : r ≤ 1 := le_of_square (by norm_num) (by nlinarith)
  have hcr : c * r ≤ c := by
    nlinarith [mul_le_mul_of_nonneg_left hr1 hc.le]
  have hlog : Real.log (1 / c) = 2 * (T - s) := by
    dsimp [c]
    rw [one_div, Real.log_inv, Real.log_exp]
    ring
  change c * (1 - 2 * s - r) = 1 - χ at he
  change barrierG c (c * r) = χ - barrierW c 1 - c * T
  rw [barrierG, w_right hc hc1, hlog]
  have hW : barrierW c (c * r) = c * r ^ 2 / 4 := by
    rw [barrierW, if_pos hcr]
    field_simp
    <;> ring
  rw [hW, hr]
  linarith

private lemma coupled_lower {χ T s : ℝ} (hT : 0 ≤ T)
    (p : AdmissibleScalarTraj χ T)
    (hs0 : 0 ≤ s) (hs4 : s ≤ 1 / 4) (hsT : s ≤ T)
    (he : coupledRootLHS T s = 1 - χ) :
    coupledFloorAt T s ≤ p.y T := by
  let c := Real.exp (-2 * (T - s))
  have hc : 0 < c := Real.exp_pos _
  have hb := barrier_compare hT p hc
  have hi := barrier_identity hs0 hs4 hsT he
  change barrierG c (coupledFloorAt T s) = χ - barrierW c 1 - c * T at hi
  rw [← hi] at hb
  by_contra! hlt
  have hp : 0 ≤ coupledFloorAt T s := by
    unfold coupledFloorAt
    positivity
  exact (not_lt.mpr hb) (g_strict hc (p.y_nonneg T ⟨hT, le_rfl⟩) hp hlt)

theorem coupled_survival_floor_and_beltrami {χ₀ τ : ℝ} (hτ : 0 ≤ τ)
    (traj : AdmissibleScalarTraj χ₀ τ) :
    (1 / 2 < χ₀ → χ₀ < 1 → tauSw χ₀ < τ → τ < tauKill χ₀ →
      ∀ sstar ∈ Ioo (0 : ℝ) (min τ (1 / 4 : ℝ)),
        coupledRootLHS τ sstar = 1 - χ₀ →
        coupledFloorAt τ sstar ≤ traj.y τ) ∧
    (χ₀ = 1 → traj.y τ = Real.exp (-2 * τ)) := by
  constructor
  · intro _ _ _ _ s hs he
    exact coupled_lower hτ traj hs.1.le
      (hs.2.le.trans (min_le_right _ _))
      (hs.2.le.trans (min_le_left _ _)) he
  · intro hχ
    have hl := coupled_lower hτ traj (s := 0) le_rfl
      (by norm_num) hτ (by simp [coupledRootLHS, hχ])
    have hu : Real.exp (-2 * τ) * (-traj.y 0) ≤ -traj.y τ := by
      apply weighted_rise (g := fun s => -traj.y s) (S := traj.breaks) hτ
        traj.y_cont.neg
      intro s hs hsb
      refine ⟨_, (traj.y_deriv s hs hsb).neg, ?_⟩
      change 0 ≤ -(-traj.q s) + 2 * (-traj.y s)
      linarith [traj.q_ge s hs hsb]
    rw [traj.y_zero] at hu
    simp only [coupledFloorAt, sub_zero, mul_zero, Real.sqrt_one, mul_one] at hl
    linarith

private def ScalarLaw (y h : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ q d : ℝ, HasDerivAt y (-q) s ∧ HasDerivAt h d s ∧
    2 * y s ≤ q ∧ |d| ≤ Real.sqrt (2 * q * y s)

private def ScalarPath (a b Y H Z K : ℝ) : Prop :=
  ∃ (y h : ℝ → ℝ) (S : Finset ℝ),
    Continuous y ∧ Continuous h ∧
    y a = Y ∧ h a = H ∧ y b = Z ∧ h b = K ∧
    (∀ s ∈ Icc a b, 0 ≤ h s ∧ h s ≤ y s) ∧
    (∀ s ∈ Ioo a b, s ∉ S → ScalarLaw y h s)

private lemma law_congr {y h Y H : ℝ → ℝ} {s : ℝ}
    (hl : ScalarLaw y h s) (hy : Y =ᶠ[𝓝 s] y) (hh : H =ᶠ[𝓝 s] h) :
    ScalarLaw Y H s := by
  obtain ⟨q, d, hq, hd, h1, h2⟩ := hl
  refine ⟨q, d, hq.congr_of_eventuallyEq hy, hd.congr_of_eventuallyEq hh, ?_, ?_⟩
  · rw [hy.eq_of_nhds]
    exact h1
  · rw [hy.eq_of_nhds]
    exact h2

private lemma path_to_traj {χ T Z K : ℝ} (hp : ScalarPath 0 T 1 χ Z K) :
    ∃ p : AdmissibleScalarTraj χ T, p.y T = Z := by
  classical
  obtain ⟨y, h, S, cy, ch, y0, h0, yT, hT, hb, hl⟩ := hp
  have hex : ∀ s : ℝ, ∃ q d : ℝ, s ∈ Ioo 0 T → s ∉ S →
      HasDerivAt y (-q) s ∧ HasDerivAt h d s ∧
      2 * y s ≤ q ∧ |d| ≤ Real.sqrt (2 * q * y s) := by
    intro s
    by_cases hs : s ∈ Ioo 0 T ∧ s ∉ S
    · obtain ⟨q, d, hqd⟩ := hl s hs.1 hs.2
      exact ⟨q, d, fun _ _ => hqd⟩
    · exact ⟨0, 0, fun hi hn => (hs ⟨hi, hn⟩).elim⟩
  choose q d hqd using hex
  let p : AdmissibleScalarTraj χ T :=
    { y := y
      h := h
      q := q
      h' := d
      breaks := S
      y_zero := y0
      h_zero := h0
      y_cont := cy.continuousOn
      h_cont := ch.continuousOn
      y_nonneg := fun s hs => (hb s hs).1.trans (hb s hs).2
      h_le_y := fun s hs => by
        rw [abs_of_nonneg (hb s hs).1]
        exact (hb s hs).2
      y_deriv := fun s hs hn => (hqd s hs hn).1
      h_deriv := fun s hs hn => (hqd s hs hn).2.1
      q_ge := fun s hs hn => (hqd s hs hn).2.2.1
      h'_bound := fun s hs hn => (hqd s hs hn).2.2.2 }
  exact ⟨p, yT⟩

private lemma path_join {a b e Y H Z K U V : ℝ}
    (hab : a ≤ b) (hbe : b ≤ e)
    (p : ScalarPath a b Y H Z K) (r : ScalarPath b e Z K U V) :
    ScalarPath a e Y H U V := by
  classical
  obtain ⟨y, h, S, cy, ch, ya, ha, yb, hb, byh, lyh⟩ := p
  obtain ⟨z, k, R, cz, ck, zb, kb, ze, ke, bzk, lzk⟩ := r
  let f : ℝ → ℝ := fun x => y (min x b) + (z (max x b) - Z)
  let g : ℝ → ℝ := fun x => h (min x b) + (k (max x b) - K)
  have fl {x : ℝ} (hx : x ≤ b) : f x = y x := by
    simp [f, min_eq_left hx, max_eq_right hx, zb]
  have gl {x : ℝ} (hx : x ≤ b) : g x = h x := by
    simp [g, min_eq_left hx, max_eq_right hx, kb]
  have fr {x : ℝ} (hx : b ≤ x) : f x = z x := by
    simp only [f, min_eq_right hx, max_eq_left hx, yb]
    ring
  have gr {x : ℝ} (hx : b ≤ x) : g x = k x := by
    simp only [g, min_eq_right hx, max_eq_left hx, hb]
    ring
  refine ⟨f, g, insert b (S ∪ R), ?_, ?_, (fl hab).trans ya,
    (gl hab).trans ha, (fr hbe).trans ze, (gr hbe).trans ke, ?_, ?_⟩
  · unfold f
    fun_prop
  · unfold g
    fun_prop
  · intro s hs
    rcases le_total s b with hsb | hsb
    · rw [fl hsb, gl hsb]
      exact byh s ⟨hs.1, hsb⟩
    · rw [fr hsb, gr hsb]
      exact bzk s ⟨hsb, hs.2⟩
  · intro s hs hn
    have hne : s ≠ b := by
      intro he
      exact hn (by simp [he])
    have hnS : s ∉ S := fun h => hn (by simp [h])
    have hnR : s ∉ R := fun h => hn (by simp [h])
    rcases lt_or_gt_of_ne hne with hsb | hsb
    · apply law_congr (lyh s ⟨hs.1, hsb⟩ hnS)
      · filter_upwards [Iio_mem_nhds hsb] with x hx
        exact fl (le_of_lt hx)
      · filter_upwards [Iio_mem_nhds hsb] with x hx
        exact gl (le_of_lt hx)
    · apply law_congr (lzk s ⟨hsb, hs.2⟩ hnR)
      · filter_upwards [Ioi_mem_nhds hsb] with x hx
        exact fr (le_of_lt hx)
      · filter_upwards [Ioi_mem_nhds hsb] with x hx
        exact gr (le_of_lt hx)

private lemma exponential_path {a b Y H Z K D r : ℝ}
    (hY : 0 < Y) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hD : D ≤ 0)
    (hH : H = D + r * Y) (hZ : Z = Y * Real.exp (-2 * (b - a)))
    (hK : K = D + r * Z) (hK0 : 0 ≤ K) :
    ScalarPath a b Y H Z K := by
  let y : ℝ → ℝ := fun s => Y * Real.exp (-2 * (s - a))
  let h : ℝ → ℝ := fun s => D + r * y s
  have hy0 (s : ℝ) : 0 < y s := mul_pos hY (Real.exp_pos _)
  have hya : y a = Y := by simp [y]
  have hyb : y b = Z := hZ.symm
  have hyd (s : ℝ) : HasDerivAt y (-(2 * y s)) s := by
    unfold y
    convert ((((hasDerivAt_id' s).sub_const a).const_mul (-2 : ℝ)).exp).const_mul Y
      using 1 <;> ring
  refine ⟨y, h, ∅, ?_, ?_, hya, ?_, hyb, ?_, ?_, ?_⟩
  · unfold y
    fun_prop
  · unfold h y
    fun_prop
  · unfold h
    rw [hya, ← hH]
  · unfold h
    rw [hyb, ← hK]
  · intro s hs
    have hys : Z ≤ y s := by
      rw [hZ]
      apply mul_le_mul_of_nonneg_left _ hY.le
      exact Real.exp_le_exp.mpr (by linarith [hs.2])
    unfold h
    constructor
    · rw [hK] at hK0
      nlinarith [mul_le_mul_of_nonneg_left hys hr0]
    · nlinarith [mul_le_mul_of_nonneg_right hr1 (hy0 s).le]
  · intro s _ _
    have hhd : HasDerivAt h (r * (-(2 * y s))) s :=
      ((hyd s).const_mul r).const_add D
    refine ⟨2 * y s, r * (-(2 * y s)), hyd s, hhd, le_rfl, ?_⟩
    have hyp := hy0 s
    have he : 2 * (2 * y s) * y s = (2 * y s) ^ 2 := by ring
    rw [he, Real.sqrt_sq (by positivity), abs_of_nonpos (by
      exact mul_nonpos_of_nonneg_of_nonpos hr0 (by linarith))]
    nlinarith [mul_le_mul_of_nonneg_right hr1 hyp.le]

private lemma quadratic_path {a b Y H Z K c : ℝ}
    (hY : 0 < Y) (hc : Y ≤ c) (hH : H ≤ Y)
    (hZ : 0 ≤ Z) (hK : 0 ≤ K) (hKZ : K ≤ Z)
    (hend : Z ^ 2 = Y ^ 2 - 4 * c ^ 2 * (b - a))
    (hhend : K = H - 2 * c * (b - a)) :
    ScalarPath a b Y H Z K := by
  let A : ℝ → ℝ := fun s => Y ^ 2 - 4 * c ^ 2 * (s - a)
  let y : ℝ → ℝ := fun s => Real.sqrt (A s)
  let h : ℝ → ℝ := fun s => H - 2 * c * (s - a)
  have hc0 : 0 < c := hY.trans_le hc
  have hA (s : ℝ) : A s = Z ^ 2 + 4 * c ^ 2 * (b - s) := by
    unfold A
    rw [hend]
    ring
  have hA0 (s : ℝ) (hs : s ≤ b) : 0 ≤ A s := by
    rw [hA]
    have : 0 ≤ b - s := sub_nonneg.mpr hs
    positivity
  have hys (s : ℝ) (hs : s ≤ b) : y s ^ 2 = A s :=
    Real.sq_sqrt (hA0 s hs)
  have hya : y a = Y := by
    simp only [y, A, sub_self, mul_zero, sub_zero, Real.sqrt_sq hY.le]
  have hyb : y b = Z := by
    unfold y
    rw [hA, sub_self, mul_zero, add_zero, Real.sqrt_sq hZ]
  have hha : h a = H := by simp [h]
  have hhb : h b = K := hhend.symm
  have hyupper (s : ℝ) (hs : s ∈ Icc a b) : y s ≤ Y := by
    apply le_of_square hY.le
    rw [hys s hs.2]
    unfold A
    have ht : 0 ≤ s - a := sub_nonneg.mpr hs.1
    exact sub_le_self _ (by positivity)
  refine ⟨y, h, ∅, ?_, ?_, hya, hha, hyb, hhb, ?_, ?_⟩
  · unfold y A
    fun_prop
  · unfold h
    fun_prop
  · intro s hs
    have hhs : h s - K = 2 * c * (b - s) := by
      unfold h
      rw [hhend]
      ring
    have hge : K ≤ h s := by
      have hm : 0 ≤ 2 * c * (b - s) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hs.2)
      linarith
    have hle : h s ≤ H := by
      unfold h
      exact sub_le_self _ (mul_nonneg (by positivity) (sub_nonneg.mpr hs.1))
    have hk2 : K ^ 2 ≤ Z ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hKZ) (add_nonneg hZ hK)]
    have hgap : 0 ≤ (h s - K) * (2 * c - (h s + K)) :=
      mul_nonneg (sub_nonneg.mpr hge) (by linarith)
    have hid : y s ^ 2 = Z ^ 2 + 2 * c * (h s - K) := by
      rw [hys s hs.2, hA, hhs]
      ring
    refine ⟨hK.trans hge, le_of_square (Real.sqrt_nonneg _) ?_⟩
    nlinarith only [hgap, hk2, hid]
  · intro s hs _
    have ha0 : 0 < A s := by
      rw [hA]
      have ht := sub_pos.mpr hs.2
      positivity
    have hypos : 0 < y s := Real.sqrt_pos.2 ha0
    have hyc := (hyupper s ⟨hs.1.le, hs.2.le⟩).trans hc
    have hdA : HasDerivAt A (-(4 * c ^ 2)) s := by
      unfold A
      convert (((hasDerivAt_id' s).sub_const a).const_mul (4 * c ^ 2)).const_sub
        (Y ^ 2) using 1 <;> ring
    have hdy : HasDerivAt y (-(2 * c ^ 2 / y s)) s := by
      have hd := hdA.sqrt ha0.ne'
      unfold y
      convert hd using 1 <;> ring
    have hdh : HasDerivAt h (-2 * c) s := by
      unfold h
      convert (((hasDerivAt_id' s).sub_const a).const_mul (2 * c)).const_sub H
        using 1 <;> ring
    refine ⟨2 * c ^ 2 / y s, -2 * c, hdy, hdh, ?_, ?_⟩
    · rw [le_div_iff₀ hypos]
      nlinarith [mul_nonneg (sub_nonneg.mpr hyc) (add_nonneg hc0.le hypos.le)]
    · have he : 2 * (2 * c ^ 2 / y s) * y s = (2 * c) ^ 2 := by
        field_simp
        <;> ring
      rw [he, Real.sqrt_sq (by positivity), abs_of_nonpos (by linarith)]
      linarith

private lemma regimeA_parameters {χ t : ℝ} (hχ : 0 < χ) (hχ1 : χ < 1)
    (ht : 0 < t)
    (hreg : (χ ≤ 1 / 2 ∧ t < χ ^ 2) ∨ (1 / 2 < χ ∧ t ≤ tauSw χ)) :
    ∃ c : ℝ, 1 ≤ c ∧ 0 < unconstrainedFloor χ t ∧
      unconstrainedFloor χ t ^ 2 = 1 - 4 * c ^ 2 * t ∧
      unconstrainedFloor χ t = χ - 2 * c * t := by
  let D := t * (1 + t - χ ^ 2)
  let z := unconstrainedFloor χ t
  have hden : 0 < 1 + t := by linarith
  have hD : 0 ≤ D := by
    unfold D
    apply mul_nonneg ht.le
    nlinarith [mul_nonneg hχ.le (sub_nonneg.mpr hχ1.le)]
  have hreg' : t < χ ^ 2 ∧ (2 * t + 1 - χ) ^ 2 ≤ 2 * (1 - χ) := by
    rcases hreg with ⟨hlo, hlt⟩ | ⟨hhi, hsw⟩
    · have h2 : 2 * t ≤ χ := by
        nlinarith [mul_nonneg hχ.le (show 0 ≤ 1 - 2 * χ by linarith)]
      have h3 : 0 ≤ 2 * t + 1 - χ := by linarith
      have h4 : 2 * t + 1 - χ ≤ 1 := by linarith
      refine ⟨hlt, ?_⟩
      nlinarith [mul_nonneg (sub_nonneg.mpr h4) (add_nonneg (by norm_num : (0 : ℝ) ≤ 1) h3)]
    · have hs := switch_data hhi hχ1
      have hlt : t < χ ^ 2 := by
        nlinarith [hs.2.1, sq_nonneg (χ - 1 / 2)]
      refine ⟨hlt, ?_⟩
      unfold tauSw at hsw
      have hle : 2 * t + 1 - χ ≤ Real.sqrt (2 * (1 - χ)) := by linarith
      have hn : 0 ≤ 2 * t + 1 - χ := by linarith
      have hm := mul_nonneg (sub_nonneg.mpr hle)
        (add_nonneg (Real.sqrt_nonneg (2 * (1 - χ))) hn)
      nlinarith [Real.sq_sqrt (show 0 ≤ 2 * (1 - χ) by linarith)]
  have hDχ : D < χ ^ 2 := by
    unfold D
    nlinarith [mul_pos hden (sub_pos.mpr hreg'.1)]
  have hroot : Real.sqrt D < χ := by
    apply lt_of_square hχ.le
    rwa [Real.sq_sqrt hD]
  have hz : z = (χ - Real.sqrt D) / (1 + t) := rfl
  have hz0 : 0 < z := by
    rw [hz]
    exact div_pos (sub_pos.mpr hroot) hden
  have hzrel : χ - (1 + t) * z = Real.sqrt D := by
    rw [hz]
    field_simp
    <;> ring
  have hsquare : (χ - (1 + t) * z) ^ 2 = D := by
    rw [hzrel, Real.sq_sqrt hD]
  have hquad : (χ - z) ^ 2 = t * (1 - z ^ 2) := by
    apply mul_left_cancel₀ hden.ne'
    unfold D at hsquare
    nlinarith only [hsquare]
  have hlow : t * (2 * (1 + t) - χ) ≤ Real.sqrt D := by
    apply le_of_square (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hD]
    have hmul := mul_nonneg (mul_nonneg ht.le hden.le)
      (sub_nonneg.mpr hreg'.2)
    unfold D
    nlinarith only [hmul]
  have hzle : z ≤ χ - 2 * t := by
    apply le_of_mul_le_mul_left _ hden
    nlinarith only [hlow, hzrel]
  let c := (χ - z) / (2 * t)
  have hc : 1 ≤ c := by
    unfold c
    rw [le_div_iff₀ (by positivity : 0 < 2 * t)]
    linarith
  have he : χ - z = 2 * c * t := by
    unfold c
    field_simp
    <;> ring
  refine ⟨c, hc, hz0, ?_, ?_⟩
  · change z ^ 2 = 1 - 4 * c ^ 2 * t
    rw [he] at hquad
    apply mul_left_cancel₀ ht.ne'
    nlinarith only [hquad]
  · change z = χ - 2 * c * t
    linarith

theorem sharpness_regimeA {χ₀ τ : ℝ} (hχ0 : 0 < χ₀) (hχ1 : χ₀ < 1) (hτ0 : 0 < τ)
    (hreg : (χ₀ ≤ 1 / 2 ∧ τ < χ₀ ^ 2) ∨ (1 / 2 < χ₀ ∧ τ ≤ tauSw χ₀)) :
    ∃ traj : AdmissibleScalarTraj χ₀ τ, traj.y τ = unconstrainedFloor χ₀ τ := by
  obtain ⟨c, hc, hz, hsq, he⟩ := regimeA_parameters hχ0 hχ1 hτ0 hreg
  apply path_to_traj (K := unconstrainedFloor χ₀ τ)
  apply quadratic_path (c := c) (by norm_num) hc hχ1.le hz.le hz.le le_rfl
  · simpa using hsq
  · simpa using he

private lemma regimeB_path {χ T s : ℝ}
    (hχ : χ < 1) (hs0 : 0 ≤ s) (hsT : s ≤ T) (hs4 : s ≤ 1 / 4)
    (he : coupledRootLHS T s = 1 - χ) :
    ScalarPath 0 T 1 χ (coupledFloorAt T s) (coupledFloorAt T s) := by
  let t := T - s
  let c := Real.exp (-2 * t)
  let r := Real.sqrt (1 - 4 * s)
  let z := c * r
  let H := χ - 1 + c
  have ht0 : 0 ≤ t := sub_nonneg.mpr hsT
  have htT : t ≤ T := by dsimp [t]; linarith
  have hc : 0 < c := Real.exp_pos _
  have hr : r ^ 2 = 1 - 4 * s := Real.sq_sqrt (by linarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hz : 0 ≤ z := mul_nonneg hc.le hr0
  change c * (1 - 2 * s - r) = 1 - χ at he
  have hH : H = z + 2 * c * s := by
    dsimp [H, z]
    linarith
  have hH0 : 0 ≤ H := by
    rw [hH]
    positivity
  have hHc : H ≤ c := by dsimp [H]; linarith
  have p : ScalarPath 0 t 1 χ c H := by
    apply exponential_path (D := χ - 1) (r := 1) (by norm_num)
      (by norm_num) le_rfl (by linarith)
    · ring
    · simp [c]
    · dsimp [H]
      ring
    · exact hH0
  have q : ScalarPath t T c H z z := by
    apply quadratic_path (c := c) hc le_rfl hHc hz hz le_rfl
    · dsimp [z, t]
      rw [mul_pow, hr]
      ring
    · rw [hH]
      dsimp [t]
      ring
  exact path_join ht0 htT p q

theorem sharpness_regimeB {χ₀ τ sstar : ℝ}
    (hχ_lo : 1 / 2 < χ₀) (hχ_hi : χ₀ < 1)
    (hτ_lo : tauSw χ₀ < τ) (hτ_hi : τ < tauKill χ₀)
    (hs_mem : sstar ∈ Ioo (0 : ℝ) (min τ (1 / 4 : ℝ)))
    (hs_eq : coupledRootLHS τ sstar = 1 - χ₀) :
    ∃ traj : AdmissibleScalarTraj χ₀ τ, traj.y τ = coupledFloorAt τ sstar := by
  exact path_to_traj (regimeB_path hχ_hi hs_mem.1.le
    (hs_mem.2.le.trans (min_le_left _ _))
    (hs_mem.2.le.trans (min_le_right _ _)) hs_eq)

private lemma extinction_path {χ : ℝ} (hχ : 0 < χ) (hχ1 : χ < 1) :
    0 < tauKill χ ∧ ScalarPath 0 (tauKill χ) 1 χ 0 0 := by
  by_cases hlo : χ ≤ 1 / 2
  · rw [tauKill, if_pos hlo]
    refine ⟨by positivity, ?_⟩
    let c := 1 / (2 * χ)
    have hc : 1 ≤ c := by
      unfold c
      rw [le_div_iff₀ (by positivity : 0 < 2 * χ)]
      linarith
    apply quadratic_path (c := c) (by norm_num) hc hχ1.le le_rfl le_rfl le_rfl
    · unfold c
      field_simp
      <;> ring
    · unfold c
      field_simp
      <;> ring
  · obtain ⟨t, ht0, hk, hexp⟩ := kill_data (lt_of_not_ge hlo) hχ1
    have hk0 : 0 < tauKill χ := by rw [hk]; linarith
    have hs : (1 / 4 : ℝ) ≤ tauKill χ := by rw [hk]; linarith
    have he : coupledRootLHS (tauKill χ) (1 / 4) = 1 - χ := by
      rw [hk]
      unfold coupledRootLHS
      rw [show t + (1 / 4 : ℝ) - 1 / 4 = t by ring, hexp]
      norm_num
      <;> ring
    have hp := regimeB_path hχ1 (by norm_num : (0 : ℝ) ≤ 1 / 4) hs le_rfl he
    have hz : coupledFloorAt (tauKill χ) (1 / 4) = 0 := by
      unfold coupledFloorAt
      norm_num
    rw [hz] at hp
    exact ⟨hk0, hp⟩

private lemma small_positive_extension {χ b T ε : ℝ}
    (hb : 0 < b) (hT : b ≤ T) (hε : 0 < ε)
    (p : ScalarPath 0 b 1 χ 0 0) :
    ∃ traj : AdmissibleScalarTraj χ T, 0 < traj.y T ∧ traj.y T < ε := by
  obtain ⟨y, h, S, cy, ch, y0, h0, yb, hb', bounds, law⟩ := p
  let δ := min (ε / 2) (1 / 2 : ℝ)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨s, hs, hys⟩ :=
    intermediate_value_Icc' hb.le cy.continuousOn
      (show δ ∈ Icc (y b) (y 0) by
        rw [yb, y0]
        exact ⟨hδ.le, hδ1.le⟩)
  have hsT := hs.2.trans hT
  have hbd := bounds s hs
  have hhδ : h s ≤ δ := hys ▸ hbd.2
  have p1 : ScalarPath 0 s 1 χ δ (h s) := by
    refine ⟨y, h, S, cy, ch, y0, h0, hys, rfl, ?_, ?_⟩
    · intro x hx
      exact bounds x ⟨hx.1, hx.2.trans hs.2⟩
    · intro x hx hn
      exact law x ⟨hx.1, hx.2.trans_le hs.2⟩ hn
  let r := h s / δ
  let z := δ * Real.exp (-2 * (T - s))
  have hr0 : 0 ≤ r := div_nonneg hbd.1 hδ.le
  have hr1 : r ≤ 1 := by
    unfold r
    rw [div_le_iff₀ hδ]
    linarith
  have hz0 : 0 < z := mul_pos hδ (Real.exp_pos _)
  have hze : z < ε := by
    have hex : Real.exp (-2 * (T - s)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    exact lt_of_le_of_lt (by
      unfold z
      simpa using mul_le_mul_of_nonneg_left hex hδ.le) hδε
  have p2 : ScalarPath s T δ (h s) z (r * z) := by
    apply exponential_path (r := r) (D := 0) hδ hr0 hr1 le_rfl
    · unfold r
      rw [zero_add]
      field_simp
    · rfl
    · ring
    · exact mul_nonneg hr0 hz0.le
  obtain ⟨traj, he⟩ := path_to_traj (path_join hs.1 hsT p1 p2)
  exact ⟨traj, he.symm ▸ hz0, he.symm ▸ hze⟩

private lemma zero_helicity_path {a : ℝ} (ha : 0 < a) :
    ScalarPath 0 a 1 0 0 0 := by
  let y : ℝ → ℝ := fun s => Real.exp (-2 * s) * (1 - s / a)
  let h : ℝ → ℝ := fun _ => 0
  refine ⟨y, h, ∅, ?_, continuous_const, ?_, rfl, ?_, rfl, ?_, ?_⟩
  · unfold y
    fun_prop
  · simp [y]
  · simp [y, div_self ha.ne']
  · intro s hs
    have hle : s / a ≤ 1 := by
      rw [div_le_iff₀ ha]
      linarith [hs.2]
    exact ⟨le_rfl, mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hle)⟩
  · intro s hs _
    let q := Real.exp (-2 * s) * (2 * (1 - s / a) + 1 / a)
    have hy : HasDerivAt y (-q) s := by
      unfold y q
      convert (((hasDerivAt_id' s).const_mul (-2 : ℝ)).exp).mul
        (((hasDerivAt_id' s).div_const a).const_sub 1) using 1 <;> ring
    refine ⟨q, 0, hy, hasDerivAt_const s 0, ?_, ?_⟩
    · dsimp [q, y]
      have hp := mul_pos (Real.exp_pos (-2 * s)) (show 0 < 1 / a by positivity)
      nlinarith
    · rw [abs_zero]
      exact Real.sqrt_nonneg _

theorem sharpness_regimeC_and_chi0_zero :
    (∀ χ₀ ∈ Ioo (0 : ℝ) 1, ∀ τ : ℝ, tauKill χ₀ ≤ τ → ∀ ε > 0,
      ∃ traj : AdmissibleScalarTraj χ₀ τ, 0 < traj.y τ ∧ traj.y τ < ε) ∧
    (∀ a > 0, ∃ traj : AdmissibleScalarTraj 0 a, traj.y a = 0) := by
  constructor
  · intro χ hχ T hT ε hε
    obtain ⟨hb, hp⟩ := extinction_path hχ.1 hχ.2
    exact small_positive_extension hb hT hε hp
  · intro a ha
    exact path_to_traj (zero_helicity_path ha)

private lemma exp_quadratic_lower {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  let f : ℝ → ℝ := fun t => Real.exp t - (1 + t + t ^ 2 / 2)
  have hc : ContinuousOn f (Icc 0 x) := by
    unfold f
    fun_prop
  have hle : f 0 ≤ f x := by
    apply rise (S := ∅) hx hc
    intro t ht _
    have hd : HasDerivAt f (Real.exp t - (1 + t)) t := by
      unfold f
      convert (Real.hasDerivAt_exp t).sub
        (((hasDerivAt_id' t).const_add 1).add
          (((hasDerivAt_id' t).pow 2).div_const 2)) using 1 <;> ring
    exact ⟨_, hd, by linarith [Real.add_one_le_exp t]⟩
  simp [f] at hle
  linarith

private lemma exp_rational_upper {x : ℝ} (hx : 0 ≤ x) (hx2 : x < 2) :
    Real.exp x ≤ (1 + x / 2) / (1 - x / 2) := by
  let f : ℝ → ℝ := fun t => 1 + t / 2 - (1 - t / 2) * Real.exp t
  have hc : ContinuousOn f (Icc 0 x) := by
    unfold f
    fun_prop
  have hle : f 0 ≤ f x := by
    apply rise (S := ∅) hx hc
    intro t ht _
    have hd : HasDerivAt f ((1 - (1 - t) * Real.exp t) / 2) t := by
      unfold f
      convert (((hasDerivAt_id' t).div_const 2).const_add 1).sub
        ((((hasDerivAt_id' t).div_const 2).const_sub 1).mul
          (Real.hasDerivAt_exp t)) using 1 <;> ring
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t))
      (Real.exp_pos t).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at he
    refine ⟨_, hd, ?_⟩
    nlinarith
  rw [le_div_iff₀ (by linarith : 0 < 1 - x / 2)]
  dsimp [f] at hle
  rw [Real.exp_zero] at hle
  linarith

private lemma torus_sqrt_bounds :
    (1.70710 : ℝ) < 1 + 1 / Real.sqrt 2 ∧
    1 + 1 / Real.sqrt 2 < (1.70711 : ℝ) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hp : 0 < Real.sqrt 2 := by positivity
  have hl : (1.41421 : ℝ) < Real.sqrt 2 :=
    lt_of_square hp.le (by nlinarith)
  have hu : Real.sqrt 2 < (1.41422 : ℝ) :=
    lt_of_square (by norm_num) (by nlinarith)
  constructor
  · have ha : (0.70710 : ℝ) < 1 / Real.sqrt 2 := by
      rw [lt_div_iff₀ hp]
      linarith
    linarith
  · have ha : 1 / Real.sqrt 2 < (0.70711 : ℝ) := by
      rw [div_lt_iff₀ hp]
      linarith
    linarith

private lemma torus_exp_lower : Real.exp (0.5346 : ℝ) < 1.70710 := by
  let x : ℝ := 0.5346 / 16
  have hx : 0 ≤ x := by norm_num [x]
  have hx2 : x < 2 := by norm_num [x]
  have hb := exp_rational_upper hx hx2
  have hp := pow_le_pow_left₀ (Real.exp_pos x).le hb 16
  have he : Real.exp (0.5346 : ℝ) = Real.exp x ^ 16 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num [x]
  rw [he]
  apply lt_of_le_of_lt hp
  norm_num [x]

private lemma torus_exp_upper : (1.70711 : ℝ) < Real.exp 0.5350 := by
  let x : ℝ := 0.5350 / 16
  have hx : 0 ≤ x := by norm_num [x]
  have hb := exp_quadratic_lower hx
  have hp := pow_le_pow_left₀
    (show 0 ≤ 1 + x + x ^ 2 / 2 by positivity) hb 16
  have he : Real.exp (0.5350 : ℝ) = Real.exp x ^ 16 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num [x]
  rw [he]
  apply lt_of_lt_of_le _ hp
  norm_num [x]

private lemma crossover_bounds :
    (0.2673 : ℝ) < torusCrossoverTau ∧ torusCrossoverTau < (0.2675 : ℝ) := by
  obtain ⟨hl, hu⟩ := torus_sqrt_bounds
  have hp : 0 < 1 + 1 / Real.sqrt 2 := by positivity
  have h1 : (0.5346 : ℝ) < Real.log (1 + 1 / Real.sqrt 2) := by
    apply Real.exp_lt_exp.mp
    rw [Real.exp_log hp]
    exact torus_exp_lower.trans hl
  have h2 : Real.log (1 + 1 / Real.sqrt 2) < (0.5350 : ℝ) := by
    apply Real.exp_lt_exp.mp
    rw [Real.exp_log hp]
    exact hu.trans torus_exp_upper
  unfold torusCrossoverTau
  constructor <;> linarith

theorem torus_mode_gap_and_crossover :
    (∀ {χ₀ τ : ℝ} {y h G' : ℝ → ℝ},
      0 ≤ τ → 1 / Real.sqrt 2 < χ₀ →
      ContinuousOn y (Icc 0 τ) → ContinuousOn h (Icc 0 τ) →
      y 0 = 1 → h 0 = χ₀ → h τ ≤ y τ →
      (∀ s ∈ Ioo 0 τ, HasDerivAt (fun t => h t - (1 / Real.sqrt 2) * y t) (G' s) s) →
      (∀ s ∈ Ioo 0 τ, 0 ≤ G' s + 2 * (h s - (1 / Real.sqrt 2) * y s)) →
      torusModeGapFloor χ₀ τ ≤ y τ) ∧
    ((0.2673 : ℝ) < torusCrossoverTau ∧ torusCrossoverTau < (0.2675 : ℝ)) := by
  refine ⟨?_, crossover_bounds⟩
  intro χ τ y h G' hτ hχ cy ch y0 h0 hhy hd hn
  let g : ℝ → ℝ := fun t => h t - (1 / Real.sqrt 2) * y t
  have cg : ContinuousOn g (Icc 0 τ) :=
    ch.sub (continuousOn_const.mul cy)
  have hl := weighted_rise (S := ∅) hτ cg
    (fun s hs _ => ⟨G' s, hd s hs, hn s hs⟩)
  dsimp [g] at hl
  rw [y0, h0, mul_one] at hl
  have hden : 0 < 1 - 1 / Real.sqrt 2 := by
    linarith [torus_sqrt_bounds.2]
  unfold torusModeGapFloor
  rw [div_le_iff₀ hden]
  linarith

theorem open_shell_helicity_flux_algebra (η Br : ℝ) (rhat Jpar ve Ap : Vec3)
    (hr : IsUnitVec rhat) (hve : dotProduct ve rhat = 0) (hAp : dotProduct Ap rhat = 0) :
    dotProduct (crossProduct (crossProduct ve rhat) Ap) rhat = dotProduct ve Ap ∧
    -2 * dotProduct (crossProduct (η • Jpar - Br • crossProduct ve rhat) Ap) rhat =
      -2 * η * dotProduct (crossProduct Jpar Ap) rhat + 2 * Br * dotProduct ve Ap ∧
    (Br = 0 → Ap = 0 →
      -2 * η * dotProduct (crossProduct Jpar Ap) rhat + 2 * Br * dotProduct ve Ap = 0) := by
  have hr' : rhat 0 * rhat 0 + rhat 1 * rhat 1 + rhat 2 * rhat 2 = 1 := by
    simpa [IsUnitVec, vnormSq, dotProduct, Fin.sum_univ_three] using hr
  have hve' : ve 0 * rhat 0 + ve 1 * rhat 1 + ve 2 * rhat 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using hve
  have hAp' : Ap 0 * rhat 0 + Ap 1 * rhat 1 + Ap 2 * rhat 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using hAp
  refine ⟨?_, ?_, ?_⟩
  · simp [dotProduct, crossProduct, Fin.sum_univ_three]
    linear_combination (ve 0 * Ap 0 + ve 1 * Ap 1 + ve 2 * Ap 2) * hr' -
      (Ap 0 * rhat 0 + Ap 1 * rhat 1 + Ap 2 * rhat 2) * hve'
  · simp [dotProduct, crossProduct, Fin.sum_univ_three, Pi.smul_apply, Matrix.vecHead, Matrix.vecTail]
    linear_combination 2 * Br * ((ve 0 * Ap 0 + ve 1 * Ap 1 + ve 2 * Ap 2) * hr' -
      (Ap 0 * rhat 0 + Ap 1 * rhat 1 + Ap 2 * rhat 2) * hve')
  · intro hBr hAp0; subst hBr; subst hAp0
    simp [crossProduct, dotProduct, Fin.sum_univ_three]

end HallOhmCrustLaw.Theorem4
