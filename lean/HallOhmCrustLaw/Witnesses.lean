-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HallOhmCrustLaw.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Concrete Non-Vacuous Witnesses for `HallOhmCrustLaw`

Every core definition and input structure in `HallOhmCrustLaw.Defs` is inhabited here by a
non-trivial, physically meaningful example, ruling out vacuous or contradictory hypotheses.
-/

noncomputable section

namespace HallOhmCrustLaw.Witnesses

open MeasureTheory Set

/-- Concrete unit normal `e_z = (0, 0, 1)` satisfies `IsUnitVec`. -/
def ez : Vec3 := ![0, 0, 1]

/-- Concrete tangential current `e_x = (1, 0, 0)`. -/
def ex : Vec3 := ![1, 0, 0]

/-- Concrete unit vector `e_y = (0, 1, 0)`. -/
def ey : Vec3 := ![0, 1, 0]

theorem ez_isUnit : IsUnitVec ez := by
  simp [IsUnitVec, vnormSq, ez, dotProduct, Fin.sum_univ_three]

/-- Non-trivial tangential Hall electric field witness: with `J = e_x`, `B = e_x + e_z`, `n = e_z`,
`χ = 1`, we have `J · n = 0`, `B · n = 1 ≠ 0`, and `E_{H,∥} = -e_y ≠ 0`. -/
theorem hallElectric_tangProj_nontrivial :
    dotProduct ex ez = 0 ∧
    dotProduct (ex + ez) ez = 1 ∧
    tangProj ez (hallElectric 1 ex (ex + ez)) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [ex, ez, dotProduct, Fin.sum_univ_three]
  · simp [ex, ez, dotProduct, Fin.sum_univ_three]
  · intro h
    have h1 := congr_fun h 1
    simp [tangProj, hallElectric, ex, ez, crossProduct] at h1

/-- Non-trivial conversion ceiling witness at `Ha_* = 1`: `0 < etaHall 1 < 1`. -/
theorem etaHall_one_pos_and_lt_one : 0 < etaHall 1 ∧ etaHall 1 < 1 := by
  unfold etaHall
  have hsq : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h1 : (1 : ℝ) + 1 ^ 2 = 2 := by norm_num
  rw [h1]
  constructor
  · exact div_pos (by linarith) (by linarith)
  · rw [div_lt_one (by linarith)]
    linarith

/-- Concrete non-vacuous `AdmissibleScalarTraj 1 T` witness: the exact Beltrami eigenmode decay
`y(s) = h(s) = e^{-2s}`, `q(s) = 2 e^{-2s}`, `h'(s) = -2 e^{-2s}` on `[0, T]` for any `T > 0`. -/
def beltramiWitness (T : ℝ) : AdmissibleScalarTraj 1 T where
  y := fun s => Real.exp (-2 * s)
  h := fun s => Real.exp (-2 * s)
  q := fun s => 2 * Real.exp (-2 * s)
  h' := fun s => -2 * Real.exp (-2 * s)
  breaks := ∅
  y_zero := by norm_num
  h_zero := by norm_num
  y_cont := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  h_cont := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  y_nonneg := fun s _ => (Real.exp_pos _).le
  h_le_y := fun s _ => by rw [abs_of_pos (Real.exp_pos _)]
  y_deriv := fun s _ _ => by
    have hd : HasDerivAt (fun t : ℝ => -2 * t) (-2) s := by
      simpa using (hasDerivAt_id s).const_mul (-2 : ℝ)
    simpa [mul_comm, mul_left_comm, mul_assoc] using hd.exp
  h_deriv := fun s _ _ => by
    have hd : HasDerivAt (fun t : ℝ => -2 * t) (-2) s := by
      simpa using (hasDerivAt_id s).const_mul (-2 : ℝ)
    simpa [mul_comm, mul_left_comm, mul_assoc] using hd.exp
  q_ge := fun _ _ _ => le_rfl
  h'_bound := fun s _ _ => by
    have hexp : 0 < Real.exp (-2 * s) := Real.exp_pos _
    rw [abs_of_neg (by linarith)]
    have hsq : 2 * (2 * Real.exp (-2 * s)) * Real.exp (-2 * s) = (2 * Real.exp (-2 * s)) ^ 2 := by
      ring
    rw [hsq, Real.sqrt_sq (by linarith)]
    linarith

theorem beltramiWitness_pos (T : ℝ) (s : ℝ) : 0 < (beltramiWitness T).y s :=
  Real.exp_pos _

/-- Concrete non-vacuous Meissner Green's kernel witness: for `ℓ = 1`, `R_c = 1`, `r = 2`,
`φ₁(2) = 2² - 1³ · 2⁻¹ = 7/2 ≠ 0`. -/
theorem meissnerKernel_nontrivial : meissnerKernel 1 1 2 = 7 / 2 := by
  unfold meissnerKernel
  norm_num

/-- Concrete non-vacuous thin-crust amplification witness for `R_c = 9/10`, `R_* = 1`:
`thinCrustAmpRatio (9/10) 1 > 75`. -/
theorem thinCrustAmpRatio_nontrivial : 75 < thinCrustAmpRatio (9 / 10) 1 := by
  unfold thinCrustAmpRatio
  norm_num

/-- Concrete non-vacuous inhomogeneous solid-ball resistivity witness:
`solidBallInhomogEta 1 1 (1/2) = 17/20 > 0`. -/
theorem solidBallInhomogEta_nontrivial : solidBallInhomogEta 1 1 (1 / 2) = 17 / 20 := by
  unfold solidBallInhomogEta
  norm_num

/-- Concrete non-vacuous excess-dipole witness at midpoint `r = (R_c + R_*)/2` for `R_c = 1, R_* = 2`. -/
theorem excessDipoleWitness_nontrivial : excessDipoleWitness 1 2 (3 / 2) = 1 / 32 := by
  unfold excessDipoleWitness
  norm_num

end HallOhmCrustLaw.Witnesses
