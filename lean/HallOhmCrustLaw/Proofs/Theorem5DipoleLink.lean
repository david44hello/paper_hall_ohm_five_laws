-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HallOhmCrustLaw.Defs
public import HallOhmCrustLaw.Proofs.Theorem5HeatingFloor

@[expose] public section

/-!
# Theorem 5 Three-Mode Dipole Core-Penetration Link (`Theorem5DipoleLink`)

Directly links the 1D Meissner Green's-kernel mode heating floor (`Theorem5.mode_heating_floor_and_minimizer`
for `ℓ = 1`) summed over the three Cartesian dipole components `i : Fin 3` to the 3D vector
core-penetration heating floor `dipolePenMinHeating` and signed aligned dipole lower bound,
eliminating any disconnected scalar `hpen` hypothesis.
-/

noncomputable section

namespace HallOhmCrustLaw.Theorem5

open MeasureTheory Set

/-- Direct three-mode (`ℓ = 1`, `i : Fin 3`) derivation of the vector core-penetration heating
floor `dipolePenMinHeating` and signed aligned core-dipole lower bound from three `C²` radial
dipole potentials `u : Fin 3 → ℝ → ℝ` obeying the vacuum Robin BC at `R_*` and interface dipole
traces `u i R_* = μ₀ m_surf,i / (2 √(3π) R_*)`, `u i R_c = μ₀ m_core,i / (2 √(3π) R_c)`.
No external `hpen` hypothesis is assumed. -/
theorem dipole_three_mode_core_penetration
    {μ₀ Rc Rstar Q_extra : ℝ}
    (hμ : 0 < μ₀) (hRc : 0 < Rc) (hRcR : Rc < Rstar) (hQ_extra : 0 ≤ Q_extra)
    {η : ℝ → ℝ}
    (hη_cont : ContinuousOn η (Icc Rc Rstar))
    (hη_pos : ∀ r ∈ Icc Rc Rstar, 0 < η r)
    {u u' u'' : Fin 3 → ℝ → ℝ} {msurf mcore : Vec3}
    (hu : ∀ i : Fin 3, ∀ r ∈ Icc Rc Rstar, HasDerivAt (u i) (u' i r) r)
    (hu' : ∀ i : Fin 3, ∀ r ∈ Icc Rc Rstar, HasDerivAt (u' i) (u'' i r) r)
    (hu'_cont : ∀ i : Fin 3, ContinuousOn (u' i) (Icc Rc Rstar))
    (hu''_cont : ∀ i : Fin 3, ContinuousOn (u'' i) (Icc Rc Rstar))
    (h_robin : ∀ i : Fin 3, u' i Rstar + (1 / Rstar) * u i Rstar = 0)
    (hBstar : ∀ i : Fin 3, u i Rstar = μ₀ * msurf i / (2 * Real.sqrt (3 * Real.pi) * Rstar))
    (hBcore : ∀ i : Fin 3, u i Rc = μ₀ * mcore i / (2 * Real.sqrt (3 * Real.pi) * Rc)) :
    let Q_dip : ℝ :=
      ∑ i : Fin 3, (2 / μ₀ ^ 2) * (∫ r in Rc..Rstar, η r * (mieRadialOp 1 (u i) (u'' i) r) ^ 2)
    let Q_ohm : ℝ := Q_dip + Q_extra
    let Bp_surf : ℝ := μ₀ * vnorm msurf / (2 * Real.pi * Rstar ^ 3)
    let Qdip_min : ℝ := dipoleMinHeating μ₀ Rc Rstar Bp_surf η
    let mcore_proj : ℝ := dotProduct mcore msurf / vnorm msurf
    let Bp_core : ℝ := μ₀ * mcore_proj / (2 * Real.pi * Rc ^ 3)
    0 < resistanceIntegral 1 η Rc Rstar ∧
    dipolePenMinHeating Rc Rstar η msurf mcore ≤ Q_dip ∧
    dipolePenMinHeating Rc Rstar η msurf mcore ≤ Q_ohm ∧
    vnorm (msurf - mcore) ≤
      Real.sqrt (2 * Real.pi / 3) * Real.sqrt (resistanceIntegral 1 η Rc Rstar * Q_ohm) ∧
    (0 < vnorm msurf →
      1 - Real.sqrt (Q_ohm / Qdip_min) ≤ mcore_proj / vnorm msurf ∧
      (Rstar / Rc) ^ 3 * Bp_surf * (1 - Real.sqrt (Q_ohm / Qdip_min)) ≤ Bp_core) := by
  have hR : 0 < Rstar := hRc.trans hRcR
  have hpi : 0 < Real.pi := Real.pi_pos
  have h3pi : 0 < 3 * Real.pi := by positivity
  have hsq3pi : Real.sqrt (3 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h3pi)
  let BlmStar : Fin 3 → ℝ := fun i => μ₀ * msurf i / (Real.sqrt (3 * Real.pi) * Rstar ^ 3)
  let BlmCore : Fin 3 → ℝ := fun i => μ₀ * mcore i / (Real.sqrt (3 * Real.pi) * Rc ^ 3)
  have hmode : ∀ i : Fin 3,
      0 < resistanceIntegral 1 η Rc Rstar ∧
      modePenMinHeating 1 μ₀ Rc Rstar η (BlmStar i) (BlmCore i) ≤
        ((1 : ℝ) * ((1 : ℝ) + 1) / μ₀ ^ 2) *
          (∫ r in Rc..Rstar, η r * (mieRadialOp 1 (u i) (u'' i) r) ^ 2) := by
    intro i
    have hBs : u i Rstar = Rstar ^ 2 * BlmStar i / ((1 : ℝ) * ((1 : ℝ) + 1)) := by
      rw [hBstar i]
      dsimp only [BlmStar]
      field_simp [hR.ne', hsq3pi]; ring
    have hBc : u i Rc = Rc ^ 2 * BlmCore i / ((1 : ℝ) * ((1 : ℝ) + 1)) := by
      rw [hBcore i]
      dsimp only [BlmCore]
      field_simp [hRc.ne', hsq3pi]; ring
    have hm := mode_heating_floor_and_minimizer (ℓ := 1) le_rfl hμ hRc hRcR hη_cont hη_pos
      (hu i) (hu' i) (hu'_cont i) (hu''_cont i)
      (by simpa using h_robin i)
      (by simpa using hBs)
      (by simpa using hBc)
    exact ⟨hm.1, by simpa using hm.2.1⟩
  have hI1 : 0 < resistanceIntegral 1 η Rc Rstar := (hmode 0).1
  have hterm_eq : ∀ i : Fin 3,
      modePenMinHeating 1 μ₀ Rc Rstar η (BlmStar i) (BlmCore i) =
        3 / (2 * Real.pi * resistanceIntegral 1 η Rc Rstar) * (msurf i - mcore i) ^ 2 := by
    intro i
    unfold modePenMinHeating
    dsimp only [BlmStar, BlmCore]
    have hsq_eq : Real.sqrt (3 * Real.pi) ^ 2 = 3 * Real.pi := Real.sq_sqrt h3pi.le
    have hnum : Rstar ^ (1 + 2) * (μ₀ * msurf i / (Real.sqrt (3 * Real.pi) * Rstar ^ 3)) -
        Rc ^ (1 + 2) * (μ₀ * mcore i / (Real.sqrt (3 * Real.pi) * Rc ^ 3)) =
        (μ₀ / Real.sqrt (3 * Real.pi)) * (msurf i - mcore i) := by
      field_simp [hR.ne', hRc.ne', hsq3pi]; ring
    rw [hnum]
    rw [mul_pow, div_pow, hsq_eq]
    field_simp [hμ.ne', hpi.ne', hI1.ne']
    ring
  have hsum_eq : (∑ i : Fin 3, modePenMinHeating 1 μ₀ Rc Rstar η (BlmStar i) (BlmCore i)) =
      dipolePenMinHeating Rc Rstar η msurf mcore := by
    simp_rw [hterm_eq, ← Finset.mul_sum]
    unfold dipolePenMinHeating vnormSq dotProduct
    congr 1
    simp [Fin.sum_univ_three, sq]
  have hQ_dip_ge : dipolePenMinHeating Rc Rstar η msurf mcore ≤
      ∑ i : Fin 3, (2 / μ₀ ^ 2) * (∫ r in Rc..Rstar, η r * (mieRadialOp 1 (u i) (u'' i) r) ^ 2) := by
    rw [← hsum_eq]
    refine Finset.sum_le_sum ?_
    intro i _
    have hi := (hmode i).2
    norm_num at hi
    exact hi
  have hpen_nonneg : 0 ≤ dipolePenMinHeating Rc Rstar η msurf mcore := by
    unfold dipolePenMinHeating vnormSq dotProduct
    have hsq : 0 ≤ ∑ i : Fin 3, (msurf i - mcore i) * (msurf i - mcore i) :=
      Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    exact mul_nonneg (div_nonneg (by norm_num) (by positivity)) hsq
  have hQ_ohm_ge : dipolePenMinHeating Rc Rstar η msurf mcore ≤
      (∑ i : Fin 3, (2 / μ₀ ^ 2) * (∫ r in Rc..Rstar, η r * (mieRadialOp 1 (u i) (u'' i) r) ^ 2)) + Q_extra :=
    le_trans hQ_dip_ge (le_add_of_nonneg_right hQ_extra)
  have hQ_ohm_nonneg : 0 ≤
      (∑ i : Fin 3, (2 / μ₀ ^ 2) * (∫ r in Rc..Rstar, η r * (mieRadialOp 1 (u i) (u'' i) r) ^ 2)) + Q_extra :=
    le_trans hpen_nonneg hQ_ohm_ge
  have hvec : vnorm (msurf - mcore) ≤
      Real.sqrt (2 * Real.pi / 3) *
        Real.sqrt (resistanceIntegral 1 η Rc Rstar *
          ((∑ i : Fin 3, (2 / μ₀ ^ 2) * (∫ r in Rc..Rstar, η r * (mieRadialOp 1 (u i) (u'' i) r) ^ 2)) + Q_extra)) := by
    let Q_ohm := (∑ i : Fin 3, (2 / μ₀ ^ 2) * (∫ r in Rc..Rstar, η r * (mieRadialOp 1 (u i) (u'' i) r) ^ 2)) + Q_extra
    have hmul : vnormSq (msurf - mcore) ≤ (2 * Real.pi / 3) * (resistanceIntegral 1 η Rc Rstar * Q_ohm) := by
      have h1 : (2 * Real.pi * resistanceIntegral 1 η Rc Rstar / 3) *
          dipolePenMinHeating Rc Rstar η msurf mcore ≤
          (2 * Real.pi * resistanceIntegral 1 η Rc Rstar / 3) * Q_ohm :=
        mul_le_mul_of_nonneg_left hQ_ohm_ge (by positivity)
      have h2 : (2 * Real.pi * resistanceIntegral 1 η Rc Rstar / 3) *
          dipolePenMinHeating Rc Rstar η msurf mcore = vnormSq (msurf - mcore) := by
        unfold dipolePenMinHeating
        field_simp [hpi.ne', hI1.ne']
      linarith
    calc vnorm (msurf - mcore)
        = Real.sqrt (vnormSq (msurf - mcore)) := rfl
      _ ≤ Real.sqrt ((2 * Real.pi / 3) * (resistanceIntegral 1 η Rc Rstar * Q_ohm)) :=
          Real.sqrt_le_sqrt hmul
      _ = Real.sqrt (2 * Real.pi / 3) * Real.sqrt (resistanceIntegral 1 η Rc Rstar * Q_ohm) :=
          Real.sqrt_mul (by positivity) _
  refine ⟨hI1, hQ_dip_ge, hQ_ohm_ge, hvec, fun hmsurf_pos => ?_⟩
  have hcore := core_penetration_vector_and_signed_bounds hμ hRc hRcR hQ_ohm_nonneg hI1 hQ_ohm_ge hmsurf_pos
  exact ⟨hcore.2.2.1, hcore.2.2.2⟩

end HallOhmCrustLaw.Theorem5
