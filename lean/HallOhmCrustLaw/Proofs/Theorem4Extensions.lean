-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HallOhmCrustLaw.Defs
public import HallOhmCrustLaw.Proofs.Theorem4HelicitySurvival
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Theorem 4 Extensions: Unified Global Optimality Across Regimes A/B/C,
# Exact `χ₀ = 1/2` Phase Transition in `τ_kill`, and `𝕋³_L` Late-Time Crossover

Extends `HallOhmCrustLaw.Proofs.Theorem4HelicitySurvival` so that:
1. Regime A (`unconstrainedFloor`) is proved for EVERY `AdmissibleScalarTraj χ₀ τ` (including
   piecewise-`C¹` trajectories with arbitrary `breaks : Finset ℝ`) via the same `C¹` Lyapunov
   barrier `barrierW`.
2. `tauKill` is proved `C¹` across the `χ₀ = 1/2` phase transition, strictly increasing on
   `[0, 1)`, diverging to `+∞` as `χ₀ → 1⁻`, and strictly above `tauSw` on `(1/2, 1)`.
3. The discrete-spectrum `𝕋³_L` mode-gap floor `torusModeGapFloor χ₀ τ` is proved strictly
   below `χ₀` at `τ = 0` for every `χ₀ ∈ (1/√2, 1)` and strictly above the coupled floor
   `coupledFloorAt τ s_*` for every `τ > torusCrossoverTau` as `χ₀ → 1⁻`.
-/

noncomputable section

namespace HallOhmCrustLaw.Theorem4

open MeasureTheory Set Filter Topology

/-- Piecewise-`C¹` monotonicity helper: if `f` is continuous on `[a, b]` and has nonnegative
derivative at every point of `(a, b) \ S` for a finite break set `S`, then `f a ≤ f b`. -/
private lemma le_of_hasDerivAt_nonneg_except_finset {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (S : Finset ℝ)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, x ∉ S → ∃ d, 0 ≤ d ∧ HasDerivAt f d x) :
    f a ≤ f b := by
  classical
  have haux : ∀ n : ℕ, ∀ {a b : ℝ}, a ≤ b →
      (S.filter (fun x => a < x ∧ x < b)).card ≤ n →
      ContinuousOn f (Icc a b) →
      (∀ x ∈ Ioo a b, x ∉ S → ∃ d, 0 ≤ d ∧ HasDerivAt f d x) →
      f a ≤ f b := by
    intro n
    induction n with
    | zero =>
      intro a b hab hcard hcont hderiv
      have hempty : S.filter (fun x => a < x ∧ x < b) = ∅ :=
        Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      have hmono : MonotoneOn f (Icc a b) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont
        · intro x hx
          rw [interior_Icc] at hx
          have hxS : x ∉ S := by
            intro hmem
            have : x ∈ S.filter (fun y => a < y ∧ y < b) :=
              Finset.mem_filter.mpr ⟨hmem, hx.1, hx.2⟩
            rw [hempty] at this
            exact Finset.notMem_empty x this
          obtain ⟨d, _, hd⟩ := hderiv x hx hxS
          exact hd.differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hxS : x ∉ S := by
            intro hmem
            have : x ∈ S.filter (fun y => a < y ∧ y < b) :=
              Finset.mem_filter.mpr ⟨hmem, hx.1, hx.2⟩
            rw [hempty] at this
            exact Finset.notMem_empty x this
          obtain ⟨d, hd0, hd⟩ := hderiv x hx hxS
          rw [hd.deriv]
          exact hd0
      exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    | succ n ih =>
      intro a b hab hcard hcont hderiv
      by_cases hne : (S.filter (fun x => a < x ∧ x < b)).Nonempty
      · obtain ⟨m, hm⟩ := hne
        have hmS : m ∈ S := (Finset.mem_filter.mp hm).1
        have ham : a < m := (Finset.mem_filter.mp hm).2.1
        have hmb : m < b := (Finset.mem_filter.mp hm).2.2
        have hsub1 : S.filter (fun x => a < x ∧ x < m) ⊂ S.filter (fun x => a < x ∧ x < b) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨m, hm, by simp⟩
          · intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hxS, hax, hxm⟩
            exact Finset.mem_filter.mpr ⟨hxS, hax, hxm.trans hmb⟩
        have hsub2 : S.filter (fun x => m < x ∧ x < b) ⊂ S.filter (fun x => a < x ∧ x < b) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨m, hm, by simp⟩
          · intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hxS, hmx, hxb⟩
            exact Finset.mem_filter.mpr ⟨hxS, ham.trans hmx, hxb⟩
        have hle1 : f a ≤ f m :=
          ih ham.le (Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.card_lt_card hsub1) hcard))
            (hcont.mono (Icc_subset_Icc_right hmb.le))
            (fun x hx hxS => hderiv x ⟨hx.1, hx.2.trans hmb⟩ hxS)
        have hle2 : f m ≤ f b :=
          ih hmb.le (Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.card_lt_card hsub2) hcard))
            (hcont.mono (Icc_subset_Icc_left ham.le))
            (fun x hx hxS => hderiv x ⟨ham.trans hx.1, hx.2⟩ hxS)
        exact le_trans hle1 hle2
      · have hzero : (S.filter (fun x => a < x ∧ x < b)).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
        exact ih hab (by omega) hcont hderiv
  exact haux _ hab le_rfl hcont hderiv

/-- Continuity of `barrierW c` on `[0, ∞)` for `c > 0`. -/
private lemma barrierW_continuousOn {c : ℝ} (hc : 0 < c) :
    ContinuousOn (barrierW c) (Ici (0 : ℝ)) := by
  have hbar := barrierW_c1_and_lyapunov_ineq hc
  have hpos : ∀ y ∈ Ioi (0 : ℝ), ContinuousAt (barrierW c) y := fun y hy =>
    (hbar.2.1 y hy).continuousAt
  intro y hy
  by_cases hy0 : y = 0
  · subst hy0
    have heq : barrierW c =ᶠ[𝓝[Ici (0 : ℝ)] (0 : ℝ)] fun x => x ^ 2 / (4 * c) := by
      have hmem : Ico (0 : ℝ) c ∈ 𝓝[Ici (0 : ℝ)] (0 : ℝ) :=
        Ico_mem_nhdsGE hc
      filter_upwards [hmem] with x hx
      unfold barrierW
      simp [hx.2.le]
    have hc_poly : ContinuousWithinAt (fun x : ℝ => x ^ 2 / (4 * c)) (Ici (0 : ℝ)) 0 :=
      ((continuous_pow 2).div_const (4 * c)).continuousWithinAt
    exact hc_poly.congr_of_eventuallyEq heq (by unfold barrierW; simp [hc.le])
  · have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    exact (hpos y hypos).continuousWithinAt

/-- General Lyapunov barrier lower bound for any `AdmissibleScalarTraj χ₀ τ`:
if `c > 0` and `0 < χ₀ - barrierW c 1 - c * τ`, then `traj.y` never hits zero on `[0, τ]` and
`χ₀ - barrierW c 1 - c * τ ≤ barrierG c (traj.y τ)`. -/
theorem barrierG_lower_bound_admissible {χ₀ τ c : ℝ}
    (hτ : 0 ≤ τ) (hc : 0 < c)
    (hpos_rhs : 0 < χ₀ - barrierW c 1 - c * τ)
    (traj : AdmissibleScalarTraj χ₀ τ) :
    χ₀ - barrierW c 1 - c * τ ≤ barrierG c (traj.y τ) := by
  have hbar := barrierW_c1_and_lyapunov_ineq hc
  have hW_cont : ContinuousOn (barrierW c) (Ici (0 : ℝ)) := barrierW_continuousOn hc
  have hF_step : ∀ b ∈ Icc (0 : ℝ) τ, (∀ s ∈ Ico (0 : ℝ) b, 0 < traj.y s) →
      χ₀ - barrierW c 1 - c * b ≤ barrierG c (traj.y b) := by
    intro b hb hpos_open
    have hF_cont : ContinuousOn (fun s => traj.h s - barrierW c (traj.y s) + c * s) (Icc 0 b) := by
      have h1 : ContinuousOn traj.h (Icc 0 b) := traj.h_cont.mono (Icc_subset_Icc_right hb.2)
      have h2 : ContinuousOn (fun s => barrierW c (traj.y s)) (Icc 0 b) :=
        hW_cont.comp (traj.y_cont.mono (Icc_subset_Icc_right hb.2))
          (fun s hs => traj.y_nonneg s ⟨hs.1, hs.2.trans hb.2⟩)
      exact (h1.sub h2).add (continuous_const.mul continuous_id).continuousOn
    have hmono : traj.h 0 - barrierW c (traj.y 0) + c * 0 ≤
        traj.h b - barrierW c (traj.y b) + c * b := by
      apply le_of_hasDerivAt_nonneg_except_finset hb.1 traj.breaks hF_cont
      intro s hs hs_brk
      have hsτ : s ∈ Ioo 0 τ := ⟨hs.1, lt_of_lt_of_le hs.2 hb.2⟩
      have hy_pos : 0 < traj.y s := hpos_open s ⟨hs.1.le, hs.2⟩
      have hy_d : HasDerivAt traj.y (-traj.q s) s := traj.y_deriv s hsτ hs_brk
      have hh_d : HasDerivAt traj.h (traj.h' s) s := traj.h_deriv s hsτ hs_brk
      have hW_d : HasDerivAt (barrierW c)
          (if traj.y s ≤ c then traj.y s / (2 * c) else 1 - c / (2 * traj.y s)) (traj.y s) :=
        hbar.2.1 (traj.y s) hy_pos
      have hcomp_d : HasDerivAt (fun t => barrierW c (traj.y t))
          ((if traj.y s ≤ c then traj.y s / (2 * c) else 1 - c / (2 * traj.y s)) * (-traj.q s)) s :=
        hW_d.comp s hy_d
      have hlin_d : HasDerivAt (fun t => c * t) c s := by
        simpa using (hasDerivAt_id s).const_mul c
      refine ⟨traj.h' s - (if traj.y s ≤ c then traj.y s / (2 * c) else 1 - c / (2 * traj.y s)) * (-traj.q s) + c,
        ?_, (hh_d.sub hcomp_d).add hlin_d⟩
      have hq_ge : 2 * traj.y s ≤ traj.q s := traj.q_ge s hsτ hs_brk
      have hq_pos : 0 < traj.q s := by linarith
      set u : ℝ := Real.sqrt (traj.q s / (2 * traj.y s))
      have hu_ge : 1 ≤ u := by
        have h1 : (1 : ℝ) ≤ traj.q s / (2 * traj.y s) := by
          rw [one_le_div (by linarith)]
          exact hq_ge
        simpa [u] using Real.sqrt_le_sqrt h1
      have hu_sq : u ^ 2 = traj.q s / (2 * traj.y s) :=
        Real.sq_sqrt (div_nonneg hq_pos.le (by linarith))
      have hq_eq : traj.q s = 2 * traj.y s * u ^ 2 := by
        rw [hu_sq]; field_simp [hy_pos.ne']
      have hsqrt_eq : Real.sqrt (2 * traj.q s * traj.y s) = 2 * traj.y s * u := by
        have h1 : 2 * traj.q s * traj.y s = (2 * traj.y s) ^ 2 * (traj.q s / (2 * traj.y s)) := by
          field_simp [hy_pos.ne']
        rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
      have hh'_ge : -(2 * traj.y s * u) ≤ traj.h' s := by
        have hbnd := traj.h'_bound s hsτ hs_brk
        rw [hsqrt_eq] at hbnd
        exact (abs_le.mp hbnd).1
      have hlyap := hbar.2.2.1 (traj.y s) hy_pos u hu_ge
      rw [hq_eq]
      linarith
    have hhb : traj.h b ≤ traj.y b := (abs_le.mp (traj.h_le_y b hb)).2
    rw [traj.h_zero, traj.y_zero, mul_zero, add_zero] at hmono
    unfold barrierG
    linarith
  have hno_zero : ∀ s ∈ Ico (0 : ℝ) τ, 0 < traj.y s := by
    by_contra hcontra
    push Not at hcontra
    let Z : Set ℝ := {t ∈ Icc (0 : ℝ) τ | traj.y t = 0}
    have hZ_ne : Z.Nonempty := by
      obtain ⟨s, hs, hys⟩ := hcontra
      exact ⟨s, ⟨hs.1, hs.2.le⟩, le_antisymm hys (traj.y_nonneg s ⟨hs.1, hs.2.le⟩)⟩
    have hZ_closed : IsClosed Z := by
      have hcl : IsClosed (Icc (0 : ℝ) τ) := isClosed_Icc
      exact traj.y_cont.preimage_isClosed_of_isClosed hcl isClosed_singleton
    have hZ_bdd : BddBelow Z := ⟨0, fun t ht => ht.1.1⟩
    let t0 : ℝ := sInf Z
    have ht0_mem : t0 ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
    have ht0_Icc : t0 ∈ Icc (0 : ℝ) τ := ht0_mem.1
    have hyt0 : traj.y t0 = 0 := ht0_mem.2
    have ht0_min : ∀ s ∈ Ico (0 : ℝ) t0, 0 < traj.y s := by
      intro s hs
      have hsIcc : s ∈ Icc (0 : ℝ) τ := ⟨hs.1, hs.2.le.trans ht0_Icc.2⟩
      have hnn : 0 ≤ traj.y s := traj.y_nonneg s hsIcc
      refine lt_of_le_of_ne hnn ?_
      intro h0
      have hsZ : s ∈ Z := ⟨hsIcc, h0.symm⟩
      exact not_lt_of_ge (csInf_le hZ_bdd hsZ) hs.2
    have hbound := hF_step t0 ht0_Icc ht0_min
    rw [hyt0, hbar.2.2.2.1] at hbound
    have hct : c * t0 ≤ c * τ := mul_le_mul_of_nonneg_left ht0_Icc.2 hc.le
    linarith
  exact hF_step τ ⟨hτ, le_rfl⟩ hno_zero

/-- Theorem 4(b) Regime A global lower bound over ALL `AdmissibleScalarTraj χ₀ τ` (including
piecewise-`C¹` trajectories with arbitrary `breaks : Finset ℝ`), proved directly from the `C¹`
Lyapunov barrier `barrierW` at `c = (χ₀ - y_*) / (2 τ) ≥ 1`. -/
theorem regimeA_survival_floor_admissible {χ₀ τ : ℝ}
    (hχ0 : 0 < χ₀) (hχ1 : χ₀ < 1) (hτ0 : 0 < τ)
    (hreg : (χ₀ ≤ 1 / 2 ∧ τ < χ₀ ^ 2) ∨ (1 / 2 < χ₀ ∧ τ ≤ tauSw χ₀))
    (traj : AdmissibleScalarTraj χ₀ τ) :
    unconstrainedFloor χ₀ τ ≤ traj.y τ := by
  have hτ_lt_sq : τ < χ₀ ^ 2 := by
    rcases hreg with ⟨_, hlt⟩ | ⟨hgt, hle⟩
    · exact hlt
    · have h1m : 0 < 1 - χ₀ := by linarith
      have hsw_lt : tauSw χ₀ < χ₀ ^ 2 := by
        unfold tauSw
        have hsq : Real.sqrt (2 * (1 - χ₀)) < 2 * χ₀ ^ 2 + (1 - χ₀) := by
          have hrhs_pos : 0 < 2 * χ₀ ^ 2 + (1 - χ₀) := by nlinarith
          rw [← Real.sqrt_sq hrhs_pos.le]
          apply Real.sqrt_lt_sqrt (by linarith)
          have hfac : (2 * χ₀ ^ 2 + (1 - χ₀)) ^ 2 - 2 * (1 - χ₀) =
              (2 * χ₀ - 1) * (2 * χ₀ ^ 3 - χ₀ ^ 2 + 2 * χ₀ + 1) := by ring
          have hcub : 0 < 2 * χ₀ ^ 3 - χ₀ ^ 2 + 2 * χ₀ + 1 := by
            have : 0 ≤ χ₀ ^ 2 * (2 * χ₀ - 1) := mul_nonneg (sq_nonneg χ₀) (by linarith)
            linarith
          nlinarith
        linarith
      exact lt_of_le_of_lt hle hsw_lt
  set ystar : ℝ := unconstrainedFloor χ₀ τ
  have hdisc_pos : 0 < τ * (1 + τ - χ₀ ^ 2) := by
    have : 0 < 1 + τ - χ₀ ^ 2 := by nlinarith
    positivity
  have hsq_lt : Real.sqrt (τ * (1 + τ - χ₀ ^ 2)) < χ₀ := by
    calc Real.sqrt (τ * (1 + τ - χ₀ ^ 2))
        < Real.sqrt (χ₀ ^ 2) := Real.sqrt_lt_sqrt hdisc_pos.le (by nlinarith)
      _ = χ₀ := Real.sqrt_sq hχ0.le
  have hystar_pos : 0 < ystar := by
    unfold ystar unconstrainedFloor
    exact div_pos (by linarith) (by linarith)
  have hystar_lt_chi : ystar < χ₀ := by
    unfold ystar unconstrainedFloor
    rw [div_lt_iff₀ (by linarith)]
    have hsq_pos : 0 < Real.sqrt (τ * (1 + τ - χ₀ ^ 2)) := Real.sqrt_pos.mpr hdisc_pos
    nlinarith
  have hP_zero : (1 + τ) * ystar ^ 2 - 2 * χ₀ * ystar + (χ₀ ^ 2 - τ) = 0 := by
    have h1 : (1 + τ) * ystar = χ₀ - Real.sqrt (τ * (1 + τ - χ₀ ^ 2)) := by
      unfold ystar unconstrainedFloor
      field_simp [(by linarith : (1 : ℝ) + τ ≠ 0)]
    have h2 : (χ₀ - (1 + τ) * ystar) ^ 2 = τ * (1 + τ - χ₀ ^ 2) := by
      rw [h1]
      have : χ₀ - (χ₀ - Real.sqrt (τ * (1 + τ - χ₀ ^ 2))) = Real.sqrt (τ * (1 + τ - χ₀ ^ 2)) := by ring
      rw [this, Real.sq_sqrt hdisc_pos.le]
    nlinarith
  have hτ_le_sw : τ ≤ tauSw χ₀ := by
    rcases hreg with ⟨hle_half, hlt_sq⟩ | ⟨_, hle_sw⟩
    · have h1m : 0 < 1 - χ₀ := by linarith
      have hsq_le : (2 * τ + 1 - χ₀) ^ 2 ≤ 2 * (1 - χ₀) := by
        have h1 : 2 * τ + 1 - χ₀ ≤ 2 * χ₀ ^ 2 + 1 - χ₀ := by linarith
        have h2 : 0 < 2 * τ + 1 - χ₀ := by linarith
        have h3 : (2 * χ₀ ^ 2 + 1 - χ₀) ^ 2 - 2 * (1 - χ₀) =
            (2 * χ₀ - 1) * (2 * χ₀ ^ 3 - χ₀ ^ 2 + 2 * χ₀ + 1) := by ring
        have h4 : 0 < 2 * χ₀ ^ 3 - χ₀ ^ 2 + 2 * χ₀ + 1 := by nlinarith [sq_nonneg χ₀]
        nlinarith
      have hsq : 2 * τ + 1 - χ₀ ≤ Real.sqrt (2 * (1 - χ₀)) := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * τ + 1 - χ₀)]
        exact Real.sqrt_le_sqrt hsq_le
      unfold tauSw; linarith
    · exact hle_sw
  have hP_shift : (1 + τ) * (χ₀ - 2 * τ) ^ 2 - 2 * χ₀ * (χ₀ - 2 * τ) + (χ₀ ^ 2 - τ) ≤ 0 := by
    have hfac : (1 + τ) * (χ₀ - 2 * τ) ^ 2 - 2 * χ₀ * (χ₀ - 2 * τ) + (χ₀ ^ 2 - τ) =
        τ * ((2 * τ + 1 - χ₀) ^ 2 - 2 * (1 - χ₀)) := by ring
    rw [hfac]
    have h1 : 2 * τ + 1 - χ₀ ≤ Real.sqrt (2 * (1 - χ₀)) := by
      unfold tauSw at hτ_le_sw; linarith
    have h2 : 0 ≤ 2 * τ + 1 - χ₀ := by linarith
    have h3 : (2 * τ + 1 - χ₀) ^ 2 ≤ 2 * (1 - χ₀) := by
      calc (2 * τ + 1 - χ₀) ^ 2 ≤ (Real.sqrt (2 * (1 - χ₀))) ^ 2 := by nlinarith
        _ = 2 * (1 - χ₀) := Real.sq_sqrt (by linarith)
    nlinarith
  set c : ℝ := (χ₀ - ystar) / (2 * τ)
  have hc_ge_one : 1 ≤ c := by
    have hystar_le : ystar ≤ χ₀ - 2 * τ := by
      have hdisc_ge : 2 * τ * (1 + τ) - χ₀ * τ ≤ Real.sqrt (τ * (1 + τ - χ₀ ^ 2)) := by
        by_cases hneg : 2 * τ * (1 + τ) - χ₀ * τ ≤ 0
        · exact le_trans hneg (Real.sqrt_nonneg _)
        · push Not at hneg
          rw [← Real.sqrt_sq hneg.le]
          apply Real.sqrt_le_sqrt
          nlinarith
      unfold ystar unconstrainedFloor
      rw [div_le_iff₀ (by linarith)]
      linarith
    unfold c
    rw [one_le_div (by linarith)]
    linarith
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc_ge_one
  have hc_eq : 4 * c ^ 2 * τ = 1 - ystar ^ 2 := by
    unfold c
    have hsq : (χ₀ - ystar) ^ 2 = τ * (1 - ystar ^ 2) := by linarith
    field_simp [hτ0.ne']
    linarith
  have hW1 : barrierW c 1 = 1 / (4 * c) := by
    unfold barrierW
    simp [hc_ge_one]
  have hG_ystar : barrierG c ystar = χ₀ - barrierW c 1 - c * τ := by
    have hy_le_c : ystar ≤ c := le_trans (le_trans hystar_lt_chi.le hχ1.le) hc_ge_one
    rw [hW1]
    unfold barrierG barrierW
    simp only [hy_le_c, ↓reduceIte]
    have h2ct : 2 * c * τ = χ₀ - ystar := by
      unfold c; field_simp [hτ0.ne']
    field_simp [hc_pos.ne']
    nlinarith
  have hbar := barrierW_c1_and_lyapunov_ineq hc_pos
  have hG_pos : 0 < χ₀ - barrierW c 1 - c * τ := by
    rw [← hG_ystar, ← hbar.2.2.2.1]
    exact hbar.2.2.2.2 (le_refl 0) hystar_pos.le hystar_pos
  have hlow := barrierG_lower_bound_admissible hτ0.le hc_pos hG_pos traj
  rw [← hG_ystar] at hlow
  by_contra hlt
  push Not at hlt
  have hstrict := hbar.2.2.2.2 (traj.y_nonneg τ ⟨hτ0.le, le_rfl⟩) hystar_pos.le hlt
  linarith

/-- Theorem 4(b) exact `χ₀ = 1/2` phase transition of the extinction horizon `tauKill`:
`tauKill 0 = 0`, `tauKill (1/2) = 1/4`, `tauKill` is `C¹` on `(-∞, 1)` (including matching
derivative `1` at `χ₀ = 1/2`), strictly increasing on `[0, 1)`, diverges to `+∞` as `χ₀ → 1⁻`,
and obeys `tauSw χ₀ < tauKill χ₀` throughout `(1/2, 1)`. -/
theorem tauKill_phase_transition :
    tauKill 0 = 0 ∧
    tauKill (1 / 2) = 1 / 4 ∧
    (∀ χ₀ < 1, HasDerivAt tauKill
      (if χ₀ ≤ 1 / 2 then 2 * χ₀ else 1 / (2 * (1 - χ₀))) χ₀) ∧
    StrictMonoOn tauKill (Ico (0 : ℝ) 1) ∧
    Tendsto tauKill (𝓝[<] (1 : ℝ)) atTop ∧
    (∀ χ₀ ∈ Ioo (1 / 2 : ℝ) 1, tauSw χ₀ < tauKill χ₀) := by
  have h0 : tauKill 0 = 0 := by unfold tauKill; norm_num
  have hhalf : tauKill (1 / 2) = 1 / 4 := by unfold tauKill; norm_num
  have hderiv_right_fn : ∀ x < (1 : ℝ),
      HasDerivAt (fun t => (1 / 4 : ℝ) + (1 / 2 : ℝ) * Real.log (1 / (2 * (1 - t))))
        (1 / (2 * (1 - x))) x := by
    intro x hx
    have h1mx : 0 < 1 - x := by linarith
    have hinner : HasDerivAt (fun t : ℝ => 1 / (2 * (1 - t))) (1 / (2 * (1 - x) ^ 2)) x := by
      have hd1 : HasDerivAt (fun t : ℝ => 2 * (1 - t)) (-2) x := by
        simpa using ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul 2
      have hd2 : HasDerivAt (fun t : ℝ => 1 / (2 * (1 - t))) (-(-2) / (2 * (1 - x)) ^ 2) x :=
        (hd1.inv (by linarith : 2 * (1 - x) ≠ 0)).congr_of_eventuallyEq
          (Eventually.of_forall fun t => by show 1 / (2 * (1 - t)) = (2 * (1 - t))⁻¹; rw [one_div])
      convert hd2 using 1
      field_simp [h1mx.ne']
    have hlog := hinner.log (by positivity : 1 / (2 * (1 - x)) ≠ 0)
    have hmul := (hlog.const_mul (1 / 2 : ℝ)).const_add (1 / 4 : ℝ)
    convert hmul using 1
    field_simp [h1mx.ne']
  have hderiv : ∀ χ₀ < (1 : ℝ),
      HasDerivAt tauKill (if χ₀ ≤ 1 / 2 then 2 * χ₀ else 1 / (2 * (1 - χ₀))) χ₀ := by
    intro χ₀ hχ1
    rcases lt_trichotomy χ₀ (1 / 2 : ℝ) with hlt | heq | hgt
    · split_ifs with h
      · have hev : tauKill =ᶠ[𝓝 χ₀] fun t => t ^ 2 := by
          filter_upwards [gt_mem_nhds hlt] with t ht
          unfold tauKill; split_ifs with h'
          · rfl
          · exact absurd ht.le h'
        convert (hasDerivAt_pow 2 χ₀).congr_of_eventuallyEq hev using 1
        ring
      · exact absurd hlt.le h
    · subst heq
      split_ifs with h
      · have hleft : HasDerivWithinAt tauKill (1 : ℝ) (Iic (1 / 2 : ℝ)) (1 / 2) := by
          have h1 : HasDerivWithinAt (fun t : ℝ => t ^ 2) (1 : ℝ) (Iic (1 / 2 : ℝ)) (1 / 2) := by
            simpa using (hasDerivAt_pow 2 (1 / 2 : ℝ)).hasDerivWithinAt
          refine h1.congr (fun t ht => ?_) (by unfold tauKill; norm_num)
          have htle : t ≤ 1 / 2 := ht
          unfold tauKill; split_ifs with h'
          · rfl
          · exact absurd htle h'
        have hright : HasDerivWithinAt tauKill (1 : ℝ) (Ici (1 / 2 : ℝ)) (1 / 2) := by
          have h1 : HasDerivWithinAt
              (fun t => (1 / 4 : ℝ) + (1 / 2 : ℝ) * Real.log (1 / (2 * (1 - t))))
              (1 : ℝ) (Ici (1 / 2 : ℝ)) (1 / 2) := by
            have := (hderiv_right_fn (1 / 2) (by norm_num)).hasDerivWithinAt (s := Ici (1 / 2 : ℝ))
            convert this using 1; norm_num
          refine h1.congr (fun t ht => ?_) (by unfold tauKill; norm_num)
          by_cases hteq : t = 1 / 2
          · subst hteq; unfold tauKill; norm_num
          · have htgt : 1 / 2 < t := lt_of_le_of_ne ht (Ne.symm hteq)
            unfold tauKill; split_ifs with h'
            · linarith
            · rfl
        have hcomb := hleft.union hright
        rw [Iic_union_Ici, hasDerivWithinAt_univ] at hcomb
        convert hcomb using 1; norm_num
      · exact absurd le_rfl h
    · split_ifs with h
      · linarith
      · have hev : tauKill =ᶠ[𝓝 χ₀] fun t => (1 / 4 : ℝ) + (1 / 2 : ℝ) * Real.log (1 / (2 * (1 - t))) := by
          filter_upwards [lt_mem_nhds hgt] with t ht
          unfold tauKill; split_ifs with h'
          · linarith
          · rfl
        exact (hderiv_right_fn χ₀ hχ1).congr_of_eventuallyEq hev
  have hmono : StrictMonoOn tauKill (Ico (0 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico 0 1)
    · exact fun x hx => (hderiv x hx.2).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      rw [(hderiv x hx.2).deriv]
      split_ifs with h
      · linarith [hx.1]
      · have : 0 < 1 - x := by linarith [hx.2]
        positivity
  have htend : Tendsto tauKill (𝓝[<] (1 : ℝ)) atTop := by
    have hev : tauKill =ᶠ[𝓝[<] (1 : ℝ)]
        fun t => (1 / 4 : ℝ) + (1 / 2 : ℝ) * Real.log (1 / (2 * (1 - t))) := by
      have hmem : Ioo (1 / 2 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
      filter_upwards [hmem] with t ht
      unfold tauKill; split_ifs with h
      · linarith [ht.1]
      · rfl
    rw [tendsto_congr' hev]
    have h1 : Tendsto (fun t : ℝ => 2 * (1 - t)) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : ContinuousAt (fun t : ℝ => 2 * (1 - t)) 1 := by fun_prop
        have ht : Tendsto (fun t : ℝ => 2 * (1 - t)) (𝓝 (1 : ℝ)) (𝓝 0) := by
          simpa using hcont.tendsto
        exact ht.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        show (0 : ℝ) < 2 * (1 - t); linarith [show t < 1 from ht]
    have h2 : Tendsto (fun t : ℝ => 1 / (2 * (1 - t))) (𝓝[<] (1 : ℝ)) atTop := by
      have hinv : Tendsto (fun t : ℝ => (2 * (1 - t))⁻¹) (𝓝[<] (1 : ℝ)) atTop :=
        tendsto_inv_nhdsGT_zero.comp h1
      simpa only [one_div] using hinv
    have h3 : Tendsto (fun t : ℝ => Real.log (1 / (2 * (1 - t)))) (𝓝[<] (1 : ℝ)) atTop :=
      Real.tendsto_log_atTop.comp h2
    have h4 : Tendsto (fun t : ℝ => (1 / 2 : ℝ) * Real.log (1 / (2 * (1 - t)))) (𝓝[<] (1 : ℝ)) atTop :=
      Tendsto.const_mul_atTop (by norm_num) h3
    exact tendsto_atTop_add_const_left (𝓝[<] (1 : ℝ)) (1 / 4 : ℝ) h4
  have hsw_lt : ∀ χ₀ ∈ Ioo (1 / 2 : ℝ) 1, tauSw χ₀ < tauKill χ₀ := by
    intro χ₀ ⟨hlo, hhi⟩
    have hnot : ¬ χ₀ ≤ 1 / 2 := not_le.mpr hlo
    unfold tauSw tauKill
    simp only [hnot, ↓reduceIte]
    set u : ℝ := 2 * (1 - χ₀)
    have hu_pos : 0 < u := by linarith
    have hu_lt : u < 1 := by linarith
    have hlog_pos : 0 < Real.log (1 / u) := Real.log_pos (by rw [one_lt_div hu_pos]; exact hu_lt)
    have hsq_nonneg : 0 < (1 - Real.sqrt u) ^ 2 := by
      have hsq_lt : Real.sqrt u < 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hu_pos.le hu_lt
      nlinarith
    have hsq_id : (1 - Real.sqrt u) ^ 2 = 1 - 2 * Real.sqrt u + u := by
      have : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
      nlinarith
    have h1m : 1 - χ₀ = u / 2 := by unfold u; ring
    linarith
  exact ⟨h0, hhalf, hderiv, hmono, htend, hsw_lt⟩

/-- Elementary exponential-linear bound: `exp(4s)(1 - 4s) ≤ 1 - 8s²` for all `s ≥ 0`. -/
private lemma exp_mul_one_sub_le (s : ℝ) (hs : 0 ≤ s) :
    Real.exp (4 * s) * (1 - 4 * s) ≤ 1 - 8 * s ^ 2 := by
  set t : ℝ := 4 * s
  have ht_nonneg : 0 ≤ t := by positivity
  have hg_nonneg : 0 ≤ (1 - t ^ 2 / 2) * Real.exp (-t) - (1 - t) := by
    have hmono : MonotoneOn (fun x : ℝ => (1 - x ^ 2 / 2) * Real.exp (-x) - (1 - x)) (Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · fun_prop
      · intro x _
        have hd : HasDerivAt (fun y : ℝ => (1 - y ^ 2 / 2) * Real.exp (-y) - (1 - y))
            ((-x) * Real.exp (-x) + (1 - x ^ 2 / 2) * (-Real.exp (-x)) - (-1)) x := by
          have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2) (-x) x := by
            have := ((hasDerivAt_pow 2 x).div_const (2 : ℝ)).const_sub 1
            convert this using 1; ring
          have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
            simpa using (hasDerivAt_neg x).exp
          have h3 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
            simpa using (hasDerivAt_id x).const_sub 1
          exact (h1.mul h2).sub h3
        exact hd.differentiableAt.differentiableWithinAt
      · intro x _
        have hd : HasDerivAt (fun y : ℝ => (1 - y ^ 2 / 2) * Real.exp (-y) - (1 - y))
            ((-x) * Real.exp (-x) + (1 - x ^ 2 / 2) * (-Real.exp (-x)) - (-1)) x := by
          have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2) (-x) x := by
            have := ((hasDerivAt_pow 2 x).div_const (2 : ℝ)).const_sub 1
            convert this using 1; ring
          have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
            simpa using (hasDerivAt_neg x).exp
          have h3 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
            simpa using (hasDerivAt_id x).const_sub 1
          exact (h1.mul h2).sub h3
        rw [hd.deriv]
        have hexp_ge : 1 + x - x ^ 2 / 2 ≤ Real.exp x := by
          have := Real.add_one_le_exp x
          nlinarith [sq_nonneg x]
        have hmul : (1 + x - x ^ 2 / 2) * Real.exp (-x) ≤ 1 := by
          calc (1 + x - x ^ 2 / 2) * Real.exp (-x)
              ≤ Real.exp x * Real.exp (-x) :=
                mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        linarith
    have h0_eq : (1 - (0 : ℝ) ^ 2 / 2) * Real.exp (-(0 : ℝ)) - (1 - 0) = 0 := by norm_num
    rw [← h0_eq]
    exact hmono ⟨le_rfl, ht_nonneg⟩ ⟨ht_nonneg, le_rfl⟩ ht_nonneg
  have hmul : Real.exp t * (1 - t) ≤ 1 - t ^ 2 / 2 := by
    have h1 : 1 - t ≤ (1 - t ^ 2 / 2) * Real.exp (-t) := by linarith
    calc Real.exp t * (1 - t)
        ≤ Real.exp t * ((1 - t ^ 2 / 2) * Real.exp (-t)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 1 - t ^ 2 / 2 := by
          rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hteq : 1 - t ^ 2 / 2 = 1 - 8 * s ^ 2 := by unfold t; ring
  rwa [hteq] at hmul

/-- Theorem 4(b) `𝕋³_L` discrete-spectrum mode-gap crossover theorem:
1. At `τ = 0`, `torusModeGapFloor χ₀ 0 < χ₀` for every `χ₀ ∈ (1/√2, 1)` (universal floor wins
   at early times).
2. For every `τ > torusCrossoverTau = ½ ln(1 + 2^{-1/2}) ≈ 0.2674`, there exists `δ > 0` such
   that for all `χ₀ ∈ (1 - δ, 1)`, `(χ₀, τ)` lies strictly in the coupled Regime B and the
   `𝕋³_L` mode-gap floor strictly exceeds the universal coupled floor:
   `coupledFloorAt τ s_* < torusModeGapFloor χ₀ τ`. -/
theorem torus_crossover_exceeds_coupled_floor :
    (∀ χ₀ ∈ Ioo (1 / Real.sqrt 2) 1, torusModeGapFloor χ₀ 0 < χ₀) ∧
    (∀ τ : ℝ, torusCrossoverTau < τ →
      ∃ δ > 0, ∀ χ₀ ∈ Ioo (1 - δ) 1,
        1 / 2 < χ₀ ∧ tauSw χ₀ < τ ∧ τ < tauKill χ₀ ∧
        ∀ sstar ∈ Ioo (0 : ℝ) (min τ (1 / 4 : ℝ)),
          coupledRootLHS τ sstar = 1 - χ₀ →
          coupledFloorAt τ sstar < torusModeGapFloor χ₀ τ) := by
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_gt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h1m_pos : 0 < 1 - 1 / Real.sqrt 2 := by
    have : 1 / Real.sqrt 2 < 1 := by rw [div_lt_one hsq2_pos]; exact hsq2_gt1
    linarith
  refine ⟨?_, ?_⟩
  · intro χ₀ ⟨_, hhi⟩
    unfold torusModeGapFloor
    simp only [mul_zero, Real.exp_zero, one_mul]
    rw [div_lt_iff₀ h1m_pos]
    have hpos : 0 < (1 - χ₀) * (1 / Real.sqrt 2) := mul_pos (by linarith) (div_pos one_pos hsq2_pos)
    nlinarith
  · intro τ hτ_gt
    have hτ_pos : 0 < τ := by
      have hcr_pos : 0 < torusCrossoverTau := by
        unfold torusCrossoverTau
        have : 1 < 1 + 1 / Real.sqrt 2 := by linarith [div_pos one_pos hsq2_pos]
        linarith [Real.log_pos this]
      exact lt_trans hcr_pos hτ_gt
    set L : ℝ := 1 / (1 - 1 / Real.sqrt 2)
    have hL_pos : 0 < L := div_pos one_pos h1m_pos
    have hL_eq : L = 2 + Real.sqrt 2 := by
      unfold L
      have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [h1m_pos.ne', hsq2_pos.ne']
      nlinarith
    set A : ℝ := L * Real.exp (-2 * τ)
    have hA_pos : 0 < A := mul_pos hL_pos (Real.exp_pos _)
    have hA_lt2 : A < 2 := by
      have h2τ : Real.log (1 + 1 / Real.sqrt 2) < 2 * τ := by
        unfold torusCrossoverTau at hτ_gt; linarith
      have hexp : 1 + 1 / Real.sqrt 2 < Real.exp (2 * τ) := by
        have hpos : 0 < 1 + 1 / Real.sqrt 2 := by positivity
        rw [← Real.exp_log hpos]
        exact Real.exp_lt_exp.mpr h2τ
      have hprod : L = 2 * (1 + 1 / Real.sqrt 2) := by
        rw [hL_eq]
        have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp [hsq2_pos.ne']
        nlinarith
      unfold A
      have hexp_neg : Real.exp (-2 * τ) = (Real.exp (2 * τ))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hprod, hexp_neg]
      calc 2 * (1 + 1 / Real.sqrt 2) * (Real.exp (2 * τ))⁻¹
          < 2 * Real.exp (2 * τ) * (Real.exp (2 * τ))⁻¹ := by
            have := Real.exp_pos (2 * τ)
            gcongr
        _ = 2 := by field_simp [(Real.exp_pos (2 * τ)).ne']
    -- Choose s0 ∈ (0, min τ (1/4)) so small that exp(2 s0) / (1 - 4 s0) < 2 / A
    have hratio_gt1 : 1 < 2 / A := by rw [one_lt_div hA_pos]; exact hA_lt2
    have hcont0 : ContinuousAt (fun s : ℝ => Real.exp (2 * s) / (1 - 4 * s)) 0 := by
      have hnum : ContinuousAt (fun s : ℝ => Real.exp (2 * s)) 0 :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
      have hden : ContinuousAt (fun s : ℝ => 1 - 4 * s) 0 :=
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt
      exact hnum.div hden (by norm_num)
    have hval0 : Real.exp (2 * (0 : ℝ)) / (1 - 4 * (0 : ℝ)) = 1 := by norm_num
    have hnbhd : {s : ℝ | Real.exp (2 * s) / (1 - 4 * s) < 2 / A} ∈ 𝓝 (0 : ℝ) :=
      hcont0.eventually (eventually_lt_nhds (by dsimp only; rw [hval0]; exact hratio_gt1))
    obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.mem_nhds_iff.mp hnbhd
    set s0 : ℝ := min (r0 / 2) (min τ (1 / 4 : ℝ) / 2)
    have hs0_pos : 0 < s0 := by
      have : 0 < min τ (1 / 4 : ℝ) := lt_min hτ_pos (by norm_num)
      positivity
    have hs0_lt_min : s0 < min τ (1 / 4 : ℝ) := by
      have : 0 < min τ (1 / 4 : ℝ) := lt_min hτ_pos (by norm_num)
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hs0_lt_quarter : s0 < 1 / 4 := lt_of_lt_of_le hs0_lt_min (min_le_right _ _)
    have hs0_ratio : Real.exp (2 * s0) / (1 - 4 * s0) < 2 / A := by
      apply hr0_sub
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs0_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    -- Bound coupledRootLHS τ s0 > 0
    have hlhs0_pos : 0 < coupledRootLHS τ s0 := by
      unfold coupledRootLHS
      have h1 : 0 < 1 - 2 * s0 - Real.sqrt (1 - 4 * s0) := by
        have hpos1 : 0 < 1 - 2 * s0 := by linarith
        have hlt : Real.sqrt (1 - 4 * s0) < 1 - 2 * s0 := by
          rw [← Real.sqrt_sq hpos1.le]
          apply Real.sqrt_lt_sqrt (by linarith)
          nlinarith
        linarith
      exact mul_pos (Real.exp_pos _) h1
    -- Pick δ > 0 small enough that χ₀ ∈ (1 - δ, 1) implies χ₀ > 1/2, tauSw χ₀ < τ < tauKill χ₀,
    -- and 1 - χ₀ < coupledRootLHS τ s0.
    have hδ_sw : ∃ δ1 > 0, ∀ χ₀ ∈ Ioo (1 - δ1) 1, tauSw χ₀ < τ := by
      have hcont : ContinuousAt tauSw 1 := by
        unfold tauSw
        fun_prop
      have hval : tauSw 1 = 0 := by unfold tauSw; norm_num
      have hmem : {x : ℝ | tauSw x < τ} ∈ 𝓝 (1 : ℝ) :=
        hcont.eventually (eventually_lt_nhds (by rw [hval]; exact hτ_pos))
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hmem
      refine ⟨r, hr_pos, fun χ₀ hχ => hr_sub ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hχ.1, hχ.2]
    have hδ_kill : ∃ δ2 > 0, ∀ χ₀ ∈ Ioo (1 - δ2) 1, τ < tauKill χ₀ := by
      have htend := tauKill_phase_transition.2.2.2.2.1
      have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), τ < tauKill x :=
        htend.eventually (eventually_gt_atTop τ)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨r, hr_pos, hr_sub⟩ := hev
      refine ⟨r, hr_pos, fun χ₀ hχ => hr_sub ?_ hχ.2⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hχ.1, hχ.2]
    obtain ⟨δ1, hδ1_pos, hδ1⟩ := hδ_sw
    obtain ⟨δ2, hδ2_pos, hδ2⟩ := hδ_kill
    set δ : ℝ := min (min (1 / 2 : ℝ) (coupledRootLHS τ s0)) (min δ1 δ2)
    have hδ_pos : 0 < δ := lt_min (lt_min (by norm_num) hlhs0_pos) (lt_min hδ1_pos hδ2_pos)
    refine ⟨δ, hδ_pos, ?_⟩
    intro χ₀ ⟨hχ_lo, hχ_hi⟩
    have hχ_half : 1 / 2 < χ₀ := by
      have : δ ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    have hδ1_le : δ ≤ δ1 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ2_le : δ ≤ δ2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hχ_sw : tauSw χ₀ < τ := hδ1 χ₀ ⟨by linarith, hχ_hi⟩
    have hχ_kill : τ < tauKill χ₀ := hδ2 χ₀ ⟨by linarith, hχ_hi⟩
    refine ⟨hχ_half, hχ_sw, hχ_kill, ?_⟩
    intro sstar ⟨hs_pos, hs_lt⟩ hseq
    -- Show sstar < s0 using strict monotonicity of coupledRootLHS τ on [0, 1/4]
    have hs_lt_s0 : sstar < s0 := by
      have h1m_lt : coupledRootLHS τ sstar < coupledRootLHS τ s0 := by
        rw [hseq]
        have : δ ≤ coupledRootLHS τ s0 := le_trans (min_le_left _ _) (min_le_right _ _)
        linarith
      by_contra hge
      push Not at hge
      have hle_exp : Real.exp (-2 * (τ - s0)) ≤ Real.exp (-2 * (τ - sstar)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hle_fac : 1 - 2 * s0 - Real.sqrt (1 - 4 * s0) ≤
          1 - 2 * sstar - Real.sqrt (1 - 4 * sstar) := by
        have h14s_nn : 0 ≤ 1 - 4 * sstar := by linarith [lt_of_lt_of_le hs_lt (min_le_right _ _)]
        have h14s0_pos : 0 < 1 - 4 * s0 := by linarith
        have hsum_pos : 0 < Real.sqrt (1 - 4 * s0) + Real.sqrt (1 - 4 * sstar) := by
          have : 0 < Real.sqrt (1 - 4 * s0) := Real.sqrt_pos.mpr h14s0_pos
          have : 0 ≤ Real.sqrt (1 - 4 * sstar) := Real.sqrt_nonneg _
          linarith
        have hsum_le2 : Real.sqrt (1 - 4 * s0) + Real.sqrt (1 - 4 * sstar) ≤ 2 := by
          have h1 : Real.sqrt (1 - 4 * s0) ≤ 1 := by
            calc Real.sqrt (1 - 4 * s0) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
              _ = 1 := Real.sqrt_one
          have h2 : Real.sqrt (1 - 4 * sstar) ≤ 1 := by
            calc Real.sqrt (1 - 4 * sstar) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
              _ = 1 := Real.sqrt_one
          linarith
        have hdiff_sq : (Real.sqrt (1 - 4 * s0) - Real.sqrt (1 - 4 * sstar)) *
            (Real.sqrt (1 - 4 * s0) + Real.sqrt (1 - 4 * sstar)) = 4 * (sstar - s0) := by
          have hsq0 := Real.sq_sqrt h14s0_pos.le
          have hsqs := Real.sq_sqrt h14s_nn
          nlinarith
        have hmul_le : 2 * (sstar - s0) * (Real.sqrt (1 - 4 * s0) + Real.sqrt (1 - 4 * sstar)) ≤
            4 * (sstar - s0) := by nlinarith
        nlinarith
      have hfac0_nonneg : 0 ≤ 1 - 2 * s0 - Real.sqrt (1 - 4 * s0) := by
        have hpos1 : 0 < 1 - 2 * s0 := by linarith
        have hlt : Real.sqrt (1 - 4 * s0) ≤ 1 - 2 * s0 := by
          rw [← Real.sqrt_sq hpos1.le]
          exact Real.sqrt_le_sqrt (by nlinarith)
        linarith
      have hge_lhs : coupledRootLHS τ s0 ≤ coupledRootLHS τ sstar :=
        mul_le_mul hle_exp hle_fac hfac0_nonneg (Real.exp_pos _).le
      linarith
    -- Now prove the elementary upper/lower bounds at sstar ∈ (0, s0):
    -- (1) exp(2 sstar) √(1 - 4 sstar) ≤ 1 - 4 sstar^2
    have h4s_lt1 : 4 * sstar < 1 := by linarith
    have h14s_pos : 0 < 1 - 4 * sstar := by linarith
    have hexp_bound : Real.exp (4 * sstar) * (1 - 4 * sstar) ≤ 1 - 8 * sstar ^ 2 :=
      exp_mul_one_sub_le sstar hs_pos.le
    have hupper_floor : Real.exp (2 * sstar) * Real.sqrt (1 - 4 * sstar) ≤ 1 - 4 * sstar ^ 2 := by
      have hrhs_nonneg : 0 ≤ 1 - 4 * sstar ^ 2 := by nlinarith
      rw [← Real.sqrt_sq hrhs_nonneg, ← Real.sqrt_sq (Real.exp_pos (2 * sstar)).le,
        ← Real.sqrt_mul (sq_nonneg _)]
      apply Real.sqrt_le_sqrt
      have hexp2 : Real.exp (2 * sstar) ^ 2 = Real.exp (4 * sstar) := by
        rw [sq, ← Real.exp_add]; ring_nf
      rw [hexp2]
      have hsq4 : 0 ≤ 16 * sstar ^ 4 := by positivity
      have hsq_exp : (1 - 4 * sstar ^ 2) ^ 2 = 1 - 8 * sstar ^ 2 + 16 * sstar ^ 4 := by ring
      linarith
    -- (2) 1 - 2 sstar - √(1 - 4 sstar) ≤ 2 sstar^2 / (1 - 4 sstar)
    have hupper_rhs : 1 - 2 * sstar - Real.sqrt (1 - 4 * sstar) ≤ 2 * sstar ^ 2 / (1 - 4 * sstar) := by
      have hden_pos : 0 < 1 - 2 * sstar + Real.sqrt (1 - 4 * sstar) := by
        have : 0 < 1 - 2 * sstar := by linarith
        have : 0 ≤ Real.sqrt (1 - 4 * sstar) := Real.sqrt_nonneg _
        linarith
      have hident : (1 - 2 * sstar - Real.sqrt (1 - 4 * sstar)) *
          (1 - 2 * sstar + Real.sqrt (1 - 4 * sstar)) = 4 * sstar ^ 2 := by
        have hsq := Real.sq_sqrt h14s_pos.le
        have hring : (1 - 2 * sstar - Real.sqrt (1 - 4 * sstar)) *
            (1 - 2 * sstar + Real.sqrt (1 - 4 * sstar)) =
            (1 - 2 * sstar) ^ 2 - Real.sqrt (1 - 4 * sstar) ^ 2 := by ring
        rw [hring, hsq]; ring
      have hden_ge : 2 * (1 - 4 * sstar) ≤ 1 - 2 * sstar + Real.sqrt (1 - 4 * sstar) := by
        have hsq_ge : 1 - 4 * sstar ≤ Real.sqrt (1 - 4 * sstar) := by
          calc 1 - 4 * sstar
              = Real.sqrt ((1 - 4 * sstar) ^ 2) := (Real.sqrt_sq h14s_pos.le).symm
            _ ≤ Real.sqrt (1 - 4 * sstar) := Real.sqrt_le_sqrt (by
                have : 0 ≤ (1 - 4 * sstar) * (4 * sstar) := by positivity
                linarith)
        linarith
      rw [le_div_iff₀ h14s_pos]
      have hdiff_nn : 0 ≤ 1 - 2 * sstar - Real.sqrt (1 - 4 * sstar) := by
        have h12 : 0 ≤ 1 - 2 * sstar := by linarith
        have hsq : Real.sqrt (1 - 4 * sstar) ≤ 1 - 2 * sstar := by
          calc Real.sqrt (1 - 4 * sstar)
              ≤ Real.sqrt ((1 - 2 * sstar) ^ 2) := Real.sqrt_le_sqrt (by
                  have : 0 ≤ 4 * sstar ^ 2 := by positivity
                  linarith)
            _ = 1 - 2 * sstar := Real.sqrt_sq h12
        linarith
      have hmul_le : (1 - 2 * sstar - Real.sqrt (1 - 4 * sstar)) * (2 * (1 - 4 * sstar)) ≤
          4 * sstar ^ 2 := by
        calc (1 - 2 * sstar - Real.sqrt (1 - 4 * sstar)) * (2 * (1 - 4 * sstar))
            ≤ (1 - 2 * sstar - Real.sqrt (1 - 4 * sstar)) *
                (1 - 2 * sstar + Real.sqrt (1 - 4 * sstar)) :=
              mul_le_mul_of_nonneg_left hden_ge hdiff_nn
          _ = 4 * sstar ^ 2 := hident
      linarith
    -- (3) Combine with exp(2 sstar)/(1 - 4 sstar) ≤ exp(2 s0)/(1 - 4 s0) < 2 / A
    have hratio_s : Real.exp (2 * sstar) / (1 - 4 * sstar) < 2 / A := by
      have h1 : Real.exp (2 * sstar) / (1 - 4 * sstar) ≤ Real.exp (2 * s0) / (1 - 4 * s0) := by
        apply div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith))
          (by linarith) (by linarith)
      exact lt_of_le_of_lt h1 hs0_ratio
    have hkey : A * Real.exp (2 * sstar) * (1 - 2 * sstar - Real.sqrt (1 - 4 * sstar)) <
        4 * sstar ^ 2 := by
      calc A * Real.exp (2 * sstar) * (1 - 2 * sstar - Real.sqrt (1 - 4 * sstar))
          ≤ A * Real.exp (2 * sstar) * (2 * sstar ^ 2 / (1 - 4 * sstar)) := by
            have : 0 ≤ A * Real.exp (2 * sstar) := by positivity
            gcongr
        _ = (A * (Real.exp (2 * sstar) / (1 - 4 * sstar))) * (2 * sstar ^ 2) := by ring
        _ < 2 * (2 * sstar ^ 2) := by
            have hA_mul : A * (Real.exp (2 * sstar) / (1 - 4 * sstar)) < 2 := by
              have := mul_lt_mul_of_pos_left hratio_s hA_pos
              rwa [mul_div_cancel₀ _ hA_pos.ne'] at this
            have h2s2 : 0 < 2 * sstar ^ 2 := by positivity
            exact mul_lt_mul_of_pos_right hA_mul h2s2
        _ = 4 * sstar ^ 2 := by ring
    -- Translate back to coupledFloorAt τ sstar < torusModeGapFloor χ₀ τ
    unfold coupledFloorAt torusModeGapFloor
    have hexp_split : Real.exp (-2 * (τ - sstar)) = Real.exp (-2 * τ) * Real.exp (2 * sstar) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp_split]
    have h1m_eq : (χ₀ - 1 / Real.sqrt 2) / (1 - 1 / Real.sqrt 2) = 1 - L * (1 - χ₀) := by
      unfold L
      field_simp [h1m_pos.ne']
      ring
    rw [mul_div_assoc, h1m_eq, ← hseq]
    unfold coupledRootLHS
    rw [hexp_split]
    have hA_rewrite : L * (Real.exp (-2 * τ) * Real.exp (2 * sstar) *
        (1 - 2 * sstar - Real.sqrt (1 - 4 * sstar))) =
        A * Real.exp (2 * sstar) * (1 - 2 * sstar - Real.sqrt (1 - 4 * sstar)) := by
      unfold A; ring
    rw [hA_rewrite]
    have hinner_lt : Real.exp (2 * sstar) * Real.sqrt (1 - 4 * sstar) <
        1 - A * Real.exp (2 * sstar) * (1 - 2 * sstar - Real.sqrt (1 - 4 * sstar)) := by
      linarith
    have hmul_lt := mul_lt_mul_of_pos_left hinner_lt (Real.exp_pos (-2 * τ))
    simpa [mul_assoc] using hmul_lt

end HallOhmCrustLaw.Theorem4
