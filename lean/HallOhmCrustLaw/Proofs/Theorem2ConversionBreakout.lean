-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HallOhmCrustLaw.Defs
public import HallOhmCrustLaw.Proofs.Lemma21EnergyGap
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib

@[expose] public section

/-!
# Theorem 2: Algebraic Poloidal--Toroidal Hall Conversion Ceiling and
# 3D Toroidal-Breakout Poisson-Bracket Selection Rule
-/

noncomputable section

namespace HallOhmCrustLaw.Theorem2

open MeasureTheory Set

/-- Theorem 2(a) exact algebraic properties of the Hall conversion ceiling
`η_Hall(Ha) = (√(1 + Ha²) - 1) / (√(1 + Ha²) + 1)` (Eq. 4.2):
range `[0, 1)`, `η_Hall(0) = 0`, `η_Hall(1) = 3 - 2√2 ∈ (0.1715, 0.1716)`,
master Lyapunov identity `(1 - λ) Ha = 2 √λ` for `Ha ≥ 0`, and small-`Ha` expansion
`0 ≤ Ha² / 4 - η_Hall(Ha) ≤ Ha⁴ / 8`. -/
theorem etaHall_properties (Ha : ℝ) :
    0 ≤ etaHall Ha ∧
    etaHall Ha < 1 ∧
    etaHall 0 = 0 ∧
    etaHall 1 = 3 - 2 * Real.sqrt 2 ∧
    (1715 / 10000 : ℝ) < etaHall 1 ∧
    etaHall 1 < (1716 / 10000 : ℝ) ∧
    (0 ≤ Ha → (1 - etaHall Ha) * Ha = 2 * Real.sqrt (etaHall Ha)) ∧
    0 ≤ Ha ^ 2 / 4 - etaHall Ha ∧
    Ha ^ 2 / 4 - etaHall Ha ≤ Ha ^ 4 / 8 := by
  let s := Real.sqrt (1 + Ha ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 + Ha ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hs : 1 ≤ s := by
    nlinarith only [hs0, hs2, sq_nonneg Ha]
  have hsub : 0 ≤ s - 1 := sub_nonneg.mpr hs
  have hd : 0 < s + 1 := by linarith
  have ha2 : Ha ^ 2 = s ^ 2 - 1 := by linarith only [hs2]
  have hη : etaHall Ha = (s - 1) / (s + 1) := rfl
  have htwo : Real.sqrt 2 ^ 2 = 2 :=
    Real.sq_sqrt (by norm_num)
  have hval : etaHall 1 = 3 - 2 * Real.sqrt 2 := by
    unfold etaHall
    rw [one_pow, show (1 : ℝ) + 1 = 2 by norm_num]
    apply (div_eq_iff (by positivity : Real.sqrt 2 + 1 ≠ 0)).2
    linear_combination 2 * htwo
  have hlo : (14142 / 10000 : ℝ) < Real.sqrt 2 := by
    nlinarith only [htwo, Real.sqrt_nonneg 2]
  have hhi : Real.sqrt 2 < (141425 / 100000 : ℝ) := by
    nlinarith only [htwo, Real.sqrt_nonneg 2]
  refine ⟨?_, ?_, ?_, hval, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hη]
    exact div_nonneg hsub hd.le
  · rw [hη]
    exact (div_lt_one hd).2 (by linarith)
  · simp [etaHall]
  · rw [hval]
    linarith only [hhi]
  · rw [hval]
    linarith only [hlo]
  · intro hHa
    have haux : (1 - etaHall Ha) * Ha / 2 = Ha / (s + 1) := by
      rw [hη]
      field_simp [hd.ne'] <;> ring
    have hsq : (Ha / (s + 1)) ^ 2 = etaHall Ha := by
      rw [div_pow, ha2, hη]
      field_simp [hd.ne'] <;> ring
    have hroot := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq (div_nonneg hHa hd.le)] at hroot
    linarith only [haux, hroot]
  · have he : Ha ^ 2 / 4 - etaHall Ha =
        (s - 1) ^ 2 * (s + 3) / (4 * (s + 1)) := by
      rw [ha2, hη]
      field_simp [hd.ne'] <;> ring
    rw [he]
    positivity
  · have he : Ha ^ 4 / 8 - (Ha ^ 2 / 4 - etaHall Ha) =
        (s - 1) ^ 3 * (s ^ 2 + 4 * s + 5) / (8 * (s + 1)) := by
      rw [show Ha ^ 4 = (Ha ^ 2) ^ 2 by ring, ha2, hη]
      field_simp [hd.ne'] <;> ring
    apply sub_nonneg.mp
    rw [he]
    positivity

private theorem vnormSq_nonneg_three (x : Vec3) : 0 ≤ vnormSq x := by
  simp only [vnormSq, dotProduct, Fin.sum_univ_three, ← pow_two]
  positivity

private theorem cross_coords_three (x y : Vec3) :
    crossProduct x y =
      ![x 1 * y 2 - x 2 * y 1,
        x 2 * y 0 - x 0 * y 2,
        x 0 * y 1 - x 1 * y 0] := by
  first
  | rfl
  | funext i
    fin_cases i <;> simp [crossProduct] <;> ring

private theorem lagrange_three (x y : Vec3) :
    vnormSq (crossProduct x y) + dotProduct x y ^ 2 =
      vnormSq x * vnormSq y := by
  simp [vnormSq, dotProduct, cross_coords_three, Fin.sum_univ_three] <;> ring

/-- Theorem 2(a) pointwise Hall transfer vector identity and bound:
`-((J^(P) + J^(T)) × B) · J^(P) = B · (J^(T) × J^(P))` and
`|B · (J^(T) × J^(P))| ≤ |B| |J^(T)| |J^(P)|`. -/
theorem hall_transfer_pointwise (B Jp Jt : Vec3) :
    -dotProduct (crossProduct (Jp + Jt) B) Jp = dotProduct B (crossProduct Jt Jp) ∧
    |dotProduct B (crossProduct Jt Jp)| ≤ vnorm B * vnorm Jt * vnorm Jp := by
  constructor
  · simp [dotProduct, cross_coords_three, Fin.sum_univ_three] <;> ring
  · have hcs : dotProduct B (crossProduct Jt Jp) ^ 2 ≤
        vnormSq B * vnormSq (crossProduct Jt Jp) := by
      linarith only [lagrange_three B (crossProduct Jt Jp),
        vnormSq_nonneg_three (crossProduct B (crossProduct Jt Jp))]
    have hcross : vnormSq (crossProduct Jt Jp) ≤ vnormSq Jt * vnormSq Jp := by
      linarith only [lagrange_three Jt Jp, sq_nonneg (dotProduct Jt Jp)]
    calc
      |dotProduct B (crossProduct Jt Jp)| =
          Real.sqrt (dotProduct B (crossProduct Jt Jp) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (vnormSq B * (vnormSq Jt * vnormSq Jp)) :=
        Real.sqrt_le_sqrt
          (hcs.trans (mul_le_mul_of_nonneg_left hcross (vnormSq_nonneg_three B)))
      _ = vnorm B * vnorm Jt * vnorm Jp := by
        simp only [vnorm, Real.sqrt_mul (vnormSq_nonneg_three B),
          Real.sqrt_mul (vnormSq_nonneg_three Jt), mul_assoc]

private theorem antitone_of_deriv_Icc {a b : ℝ} {F : ℝ → ℝ}
    (hc : ContinuousOn F (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ d : ℝ, HasDerivAt F d t ∧ d ≤ 0) :
    AntitoneOn F (Icc a b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hc
  · rw [interior_Icc]
    intro t ht
    obtain ⟨d, h, _⟩ := hd t ht
    exact h.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    obtain ⟨d, h, hd'⟩ := hd t ht
    rw [h.deriv]
    exact hd'

private theorem sqrt_young (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * c * Real.sqrt (a * b) ≤ a + c ^ 2 * b := by
  rw [Real.sqrt_mul ha]
  have h := sq_nonneg (Real.sqrt a - c * Real.sqrt b)
  rw [sub_sq, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb] at h
  linear_combination h

/-- Theorem 2(a) bidirectional algebraic conversion ceiling (Eqs. 4.3--4.4) and quadratic-form
sharpness: if `E_P' = -Q_P + T`, `E_T' = -Q_T - T` with `Q_P, Q_T ≥ 0` and `|T| ≤ Ha_* √(Q_P Q_T)`
on `[0, T]`, then `E_P + η_Hall(Ha_*) E_T` and `E_T + η_Hall(Ha_*) E_P` are non-increasing on `[0, T]`,
yielding both bidirectional conversion ceilings; moreover, for any `Ha_* ≥ 0` and `Q_T > 0`,
equality `E_P' = η_Hall(Ha_*) (-E_T')` is attained at `Q_P = η_Hall(Ha_*) Q_T` and
`T = Ha_* √(Q_P Q_T)`. -/
theorem bidirectional_conversion_ceiling {T Ha : ℝ} {Ep Ep' Et Et' Qp Qt Tr : ℝ → ℝ}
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
  obtain ⟨hl0, hl1, _, _, _, _, hmaster, _, _⟩ := etaHall_properties Ha
  have hform (p q z : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
      (hz : z ≤ Ha * Real.sqrt (p * q)) :
      (-p + z) + etaHall Ha * (-q - z) ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hl1.le)
    rw [← mul_assoc, hmaster hHa] at h
    have hy := sqrt_young p q (Real.sqrt (etaHall Ha)) hp hq
    rw [Real.sq_sqrt hl0] at hy
    linear_combination h.trans hy
  have hap : AntitoneOn (fun t => Ep t + etaHall Ha * Et t) (Icc 0 T) := by
    refine antitone_of_deriv_Icc ?_ ?_
    · exact hEp_cont.add (continuousOn_const.mul hEt_cont)
    · intro t ht
      refine ⟨_, (hEp_deriv t ht).add
        ((hEt_deriv t ht).const_mul (etaHall Ha)), ?_⟩
      rw [hEp_eq t ht, hEt_eq t ht]
      exact hform (Qp t) (Qt t) (Tr t) (hQp_nonneg t ht) (hQt_nonneg t ht)
        ((le_abs_self _).trans (hTr_bound t ht))
  have hat : AntitoneOn (fun t => Et t + etaHall Ha * Ep t) (Icc 0 T) := by
    refine antitone_of_deriv_Icc ?_ ?_
    · exact hEt_cont.add (continuousOn_const.mul hEp_cont)
    · intro t ht
      refine ⟨_, (hEt_deriv t ht).add
        ((hEp_deriv t ht).const_mul (etaHall Ha)), ?_⟩
      rw [hEp_eq t ht, hEt_eq t ht]
      have hz : -Tr t ≤ Ha * Real.sqrt (Qt t * Qp t) := by
        rw [mul_comm (Qt t) (Qp t)]
        exact (neg_le_abs _).trans (hTr_bound t ht)
      have h := hform (Qt t) (Qp t) (-Tr t) (hQt_nonneg t ht) (hQp_nonneg t ht) hz
      simpa only [sub_eq_add_neg, neg_neg] using h
  have hstart : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hend : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hp : Ep T - Ep 0 ≤ etaHall Ha * (Et 0 - Et T) := by
    have h : Ep T + etaHall Ha * Et T ≤ Ep 0 + etaHall Ha * Et 0 :=
      hap hstart hend hT
    linear_combination h
  have ht : Et T - Et 0 ≤ etaHall Ha * (Ep 0 - Ep T) := by
    have h : Et T + etaHall Ha * Ep T ≤ Et 0 + etaHall Ha * Ep 0 :=
      hat hstart hend hT
    linear_combination h
  refine ⟨hap, hat, hp, ?_, ht, ?_, ?_⟩
  · exact hp.trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (hEt_nonneg T hend)) hl0)
  · exact ht.trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (hEp_nonneg T hend)) hl0)
  · intro qt hqt
    dsimp only
    have hs : Real.sqrt (etaHall Ha * qt * qt) = Real.sqrt (etaHall Ha) * qt := by
      rw [mul_assoc, ← pow_two, Real.sqrt_mul hl0, Real.sqrt_sq hqt.le]
    have hx : (1 - etaHall Ha) * (Ha * Real.sqrt (etaHall Ha * qt * qt)) =
        2 * etaHall Ha * qt := by
      rw [← mul_assoc, hmaster hHa, hs]
      calc
        _ = 2 * (Real.sqrt (etaHall Ha)) ^ 2 * qt := by ring
        _ = _ := by rw [Real.sq_sqrt hl0]
    linear_combination hx

/-- Theorem 2(b) algebraic properties of the spherical Poisson bracket `{f, g}_{S²}`:
antisymmetry, self-annihilation `{T, T}_{S²} = 0`, Leibniz rule, single-degree suppression for
radial `χ` (`Δ_{S²} T = -ℓ(ℓ+1) T`), and axisymmetric vanishing (`∂_φ = 0`). -/
theorem poisson_bracket_selection_rules
    (fθ fφ gθ gφ hθ hφ θ : ℝ) :
    spherePoissonCoord fθ fφ gθ gφ θ = -spherePoissonCoord gθ gφ fθ fφ θ ∧
    spherePoissonCoord fθ fφ fθ fφ θ = 0 ∧
    (∀ f g : ℝ,
      spherePoissonCoord (f * gθ + g * fθ) (f * gφ + g * fφ) hθ hφ θ =
        f * spherePoissonCoord gθ gφ hθ hφ θ + g * spherePoissonCoord fθ fφ hθ hφ θ) ∧
    (∀ χ lam : ℝ,
      spherePoissonCoord (χ * (-lam * fθ)) (χ * (-lam * fφ)) fθ fφ θ = 0) ∧
    (fφ = 0 → gφ = 0 → spherePoissonCoord fθ fφ gθ gφ θ = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold spherePoissonCoord; ring
  · unfold spherePoissonCoord; ring
  · intro f g; unfold spherePoissonCoord; ring
  · intro χ lam; unfold spherePoissonCoord; ring
  · intro hf hg; unfold spherePoissonCoord; simp [hf, hg]

/-- Theorem 2(b)(ii) explicit angular-stratification counterexample:
for `T = f(r) n_x` (`Δ_{S²} T = -2 T`, `n_x = sin θ cos φ`, `n_y = sin θ sin φ`, `n_z = cos θ`)
and `χ = 1 + ε n_z`, the instantaneous Poisson bracket is `{χ Δ_{S²} T, T}_{S²} = -2 ε f² n_x n_y`. -/
theorem angular_stratification_breakout_example (f ε θ φ : ℝ) (hsin : Real.sin θ ≠ 0) :
    let nx := Real.sin θ * Real.cos φ
    let ny := Real.sin θ * Real.sin φ
    let nz := Real.cos θ
    let Tθ := f * Real.cos θ * Real.cos φ
    let Tφ := -f * Real.sin θ * Real.sin φ
    let χ := 1 + ε * nz
    let χθ := -ε * Real.sin θ
    let χφ := (0 : ℝ)
    let Fθ := χθ * (-2 * f * nx) + χ * (-2 * Tθ)
    let Fφ := χφ * (-2 * f * nx) + χ * (-2 * Tφ)
    spherePoissonCoord Fθ Fφ Tθ Tφ θ = -2 * ε * f ^ 2 * nx * ny := by
  dsimp only
  unfold spherePoissonCoord
  field_simp [hsin]
  ring

/-- Theorem 2(b)(i) uniqueness energy estimate via Young's inequality and Grönwall:
for any two solutions with difference energy `E_b ≥ 0`, `E_b(t₀) = 0`, and
`E_b'(t) ≤ -Q_b(t) + M(t) √(Q_b(t) E_b(t))` (from Cauchy--Schwarz on `∫ j · (χ J^(1) × b)`),
Young's inequality gives `E_b'(t) ≤ (M(t)² / 4) E_b(t)`, forcing `E_b(t) = 0` for all `t ∈ [t₀, T]`. -/
theorem hall_ohm_uniqueness_gronwall {t0 T : ℝ} (htT : t0 ≤ T) {Eb Eb' Qb M : ℝ → ℝ}
    (hEb_cont : ContinuousOn Eb (Icc t0 T))
    (hEb_nonneg : ∀ t ∈ Icc t0 T, 0 ≤ Eb t)
    (hEb_deriv : ∀ t ∈ Ioo t0 T, HasDerivAt Eb (Eb' t) t)
    (hQb_nonneg : ∀ t ∈ Ioo t0 T, 0 ≤ Qb t)
    (hM_cont : ContinuousOn M (Icc t0 T))
    (hbal : ∀ t ∈ Ioo t0 T, Eb' t ≤ -Qb t + M t * Real.sqrt (Qb t * Eb t))
    (h0 : Eb t0 = 0) :
    ∀ t ∈ Icc t0 T, Eb t = 0 := by
  have hmc : ContinuousOn (fun t => M t ^ 2 / 4) (Icc t0 T) :=
    (hM_cont.pow 2).div_const 4
  have hne : (Icc t0 T).Nonempty := ⟨t0, le_rfl, htT⟩
  obtain ⟨x, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hmc
  let K := M x ^ 2 / 4
  have hbound : ∀ t ∈ Ioo t0 T, Eb' t ≤ K * Eb t := by
    intro t ht
    have htc : t ∈ Icc t0 T := ⟨ht.1.le, ht.2.le⟩
    have hy := sqrt_young (Qb t) (Eb t) (M t / 2)
      (hQb_nonneg t ht) (hEb_nonneg t htc)
    have hest : Eb' t ≤ (M t ^ 2 / 4) * Eb t := by
      linear_combination hy + hbal t ht
    have hk : M t ^ 2 / 4 ≤ K := hmax htc
    exact hest.trans (mul_le_mul_of_nonneg_right hk (hEb_nonneg t htc))
  have hanti : AntitoneOn (fun t => Real.exp (-K * t) * Eb t) (Icc t0 T) := by
    refine antitone_of_deriv_Icc ?_ ?_
    · have he : Continuous (fun t : ℝ => Real.exp (-K * t)) := by fun_prop
      exact he.continuousOn.mul hEb_cont
    · intro t ht
      have hd : HasDerivAt (fun s : ℝ => Real.exp (-K * s))
          (Real.exp (-K * t) * (-K)) t := by
        simpa using ((hasDerivAt_id' t).const_mul (-K)).exp
      refine ⟨_, hd.mul (hEb_deriv t ht), ?_⟩
      have h := mul_le_mul_of_nonneg_left (hbound t ht) (Real.exp_pos (-K * t)).le
      linear_combination h
  intro t ht
  have hstart : t0 ∈ Icc t0 T := ⟨le_rfl, htT⟩
  have h : Real.exp (-K * t) * Eb t ≤ Real.exp (-K * t0) * Eb t0 :=
    hanti hstart ht ht.1
  rw [h0, mul_zero] at h
  apply le_antisymm _ (hEb_nonneg t ht)
  by_contra! hp
  exact (not_lt_of_ge h) (mul_pos (Real.exp_pos _) hp)

set_option maxHeartbeats 1000000 in
private theorem transpose_cross_three (A : Matrix (Fin 3) (Fin 3) ℝ) (x y : Vec3) :
    A.transpose.mulVec (crossProduct (A.mulVec x) (A.mulVec y)) =
      A.det • crossProduct x y := by
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three,
      cross_coords_three, Matrix.det_fin_three] <;>
    ring

/-- Theorem 2(b)(i) axial-vector reflection equivariance:
for any orthogonal reflection matrix `M ∈ O(3)` with `det M = -1`,
`M (u × v) = -(M u) × (M v)`. Consequently, under `B̃ = -M B`, `J̃ = M J`,
the Hall cross-product transforms as a polar vector: `J̃ × B̃ = M (J × B)`. -/
theorem reflection_cross_product_equivariance
    (M : Matrix (Fin 3) (Fin 3) ℝ)
    (horth : M.transpose * M = 1)
    (hdet : M.det = -1)
    (u v : Vec3) :
    M.mulVec (crossProduct u v) = -crossProduct (M.mulVec u) (M.mulVec v) ∧
    crossProduct (M.mulVec u) (-(M.mulVec v)) = M.mulVec (crossProduct u v) := by
  have hinv (w : Vec3) : M.transpose.mulVec (M.mulVec w) = w := by
    rw [Matrix.mulVec_mulVec, horth, Matrix.one_mulVec]
  have h := transpose_cross_three M.transpose (M.mulVec u) (M.mulVec v)
  simp only [Matrix.transpose_transpose, hinv, Matrix.det_transpose,
    hdet, neg_one_smul] at h
  refine ⟨h, ?_⟩
  rw [h, map_neg]

/-- Theorem 2(b)(ii) second-order single-degree breakout identity (Eq. 4.6) at the algebraic level:
for `Δ_{S²} T = -ℓ(ℓ+1) T`, antisymmetry of `{·, ·}_{S²}` combines
`{Δ_{S²} T_t, T} + {Δ_{S²} T, T_t} = {(Δ_{S²} + ℓ(ℓ+1)) T_t, T}`. -/
theorem second_order_bracket_identity (ℓ : ℕ) (χ μ₀ r : ℝ)
    (Tθ Tφ Ttθ Ttφ lapTtθ lapTtφ θ : ℝ) :
    let lam : ℝ := (ℓ : ℝ) * ((ℓ : ℝ) + 1)
    (χ / (μ₀ * r ^ 2)) *
      (spherePoissonCoord lapTtθ lapTtφ Tθ Tφ θ +
        spherePoissonCoord (-lam * Tθ) (-lam * Tφ) Ttθ Ttφ θ) =
    (χ / (μ₀ * r ^ 2)) *
      spherePoissonCoord (lapTtθ + lam * Ttθ) (lapTtφ + lam * Ttφ) Tθ Tφ θ := by
  dsimp only
  unfold spherePoissonCoord
  ring

/-- Theorem 2(b)(ii) twisted `ℓ = 1` second-order breakout criterion:
`twistedL1SecondOrder` vanishes identically on `(R_c, R_*) × S²` if and only if
`χ(r) (f₂(r) f₁'(r) - f₁(r) f₂'(r)) = 0` for all `r ∈ (R_c, R_*)`. -/
theorem twisted_l1_breakout_iff {μ₀ Rc Rstar : ℝ} (hμ : 0 < μ₀) (hRc : 0 < Rc) (hRcR : Rc < Rstar)
    {χ f₁ f₂ f₁' f₂' : ℝ → ℝ} :
    (∀ r ∈ Ioo Rc Rstar, ∀ nx ny nz : ℝ, nx ^ 2 + ny ^ 2 + nz ^ 2 = 1 →
      twistedL1SecondOrder μ₀ r (χ r) (f₁ r) (f₂ r) (f₁' r) (f₂' r) nx ny nz = 0) ↔
    (∀ r ∈ Ioo Rc Rstar, χ r * (f₂ r * f₁' r - f₁ r * f₂' r) = 0) := by
  constructor
  · intro h r hr
    have hr0 : 0 < r := hRc.trans hr.1
    by_contra hn
    have hc : χ r ≠ 0 := by
      intro hz
      exact hn (by rw [hz, zero_mul])
    have hw : f₂ r * f₁' r - f₁ r * f₂' r ≠ 0 := by
      intro hz
      exact hn (by rw [hz, mul_zero])
    have hcoef : 4 * χ r ^ 2 / (μ₀ ^ 2 * r ^ 3) ≠ 0 :=
      div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc)) (by positivity)
    have htest (x z : ℝ) (hxz : x ^ 2 + (4 / 5 : ℝ) ^ 2 + z ^ 2 = 1) :
        f₁ r * x + f₂ r * z = 0 := by
      have hh := h r hr x (4 / 5) z hxz
      unfold twistedL1SecondOrder at hh
      have hh' := (mul_eq_zero.mp hh).resolve_right (by norm_num)
      exact (mul_eq_zero.mp hh').resolve_left (mul_ne_zero hcoef hw)
    have h1 : f₁ r = 0 := by
      have hh := htest (3 / 5) 0 (by norm_num)
      linear_combination (5 / 3) * hh
    have h2 : f₂ r = 0 := by
      have hh := htest 0 (3 / 5) (by norm_num)
      linear_combination (5 / 3) * hh
    exact hw (by simp [h1, h2])
  · intro h r hr nx ny nz _
    rcases mul_eq_zero.mp (h r hr) with hc | hw
    · simp [twistedL1SecondOrder, hc]
    · simp [twistedL1SecondOrder, hw]

private theorem deriv_zero_of_eq {F : ℝ → ℝ} {d t : ℝ}
    (hd : HasDerivAt F d t) (he : d = 0) : HasDerivAt F 0 t := by
  rw [← he]
  exact hd

private theorem pure_invariant_deriv {χ f : ℝ → ℝ} {c' f' t : ℝ}
    (ht : 0 < t)
    (hc : HasDerivAt χ c' t)
    (hf : HasDerivAt f f' t)
    (he : χ t ^ 2 * f t *
      (2 * t * χ t * f' + 3 * t * f t * c' - 4 * χ t * f t) = 0) :
    HasDerivAt (fun r => χ r ^ 3 * f r ^ 2 / r ^ 4) 0 t := by
  have hd := ((hc.pow 3).mul (hf.pow 2)).div
    ((hasDerivAt_id' t).pow 4) (pow_ne_zero 4 ht.ne')
  refine deriv_zero_of_eq hd ?_
  apply div_eq_zero_iff.mpr
  left
  norm_num
  linear_combination t ^ 3 * he

/-- Theorem 2(b)(ii) pure `Y_{2,-2}` second-order breakout criterion via Mean Value Theorem:
for `h(r) = r⁻² χ(r)^{3/2} f(r)` on `(R_c, R_*)` with `f(R_*) = 0`, `χ ≥ 0`,
`pureY2m2SecondOrder` vanishes identically on `(R_c, R_*) × S²` if and only if
`χ(r) * f(r) = 0` for all `r ∈ (R_c, R_*)`. -/
theorem pure_Y2m2_breakout_iff {μ₀ Rc Rstar : ℝ} (hμ : 0 < μ₀) (hRc : 0 < Rc) (hRcR : Rc < Rstar)
    {χ χ' f f' : ℝ → ℝ}
    (hχ_cont : ContinuousOn χ (Icc Rc Rstar))
    (hf_cont : ContinuousOn f (Icc Rc Rstar))
    (hχ_nonneg : ∀ r ∈ Icc Rc Rstar, 0 ≤ χ r)
    (hχ_deriv : ∀ r ∈ Ioo Rc Rstar, HasDerivAt χ (χ' r) r)
    (hf_deriv : ∀ r ∈ Ioo Rc Rstar, HasDerivAt f (f' r) r)
    (hf_outer : f Rstar = 0) :
    (∀ r ∈ Ioo Rc Rstar, ∀ nx ny nz : ℝ, nx ^ 2 + ny ^ 2 + nz ^ 2 = 1 →
      pureY2m2SecondOrder μ₀ r (χ r) (χ' r) (f r) (f' r) nx ny nz = 0) ↔
    (∀ r ∈ Ioo Rc Rstar, χ r * f r = 0) := by
  constructor
  · intro h
    let F : ℝ → ℝ := fun r => χ r ^ 3 * f r ^ 2 / r ^ 4
    have hFc : ContinuousOn F (Icc Rc Rstar) := by
      refine ((hχ_cont.pow 3).mul (hf_cont.pow 2)).div (continuousOn_id.pow 4) ?_
      intro r hr
      exact pow_ne_zero 4 (hRc.trans_le hr.1).ne'
    have hFd : ∀ t ∈ Ioo Rc Rstar, HasDerivAt F 0 t := by
      intro t ht
      have ht0 : 0 < t := hRc.trans ht.1
      refine pure_invariant_deriv ht0 (hχ_deriv t ht) (hf_deriv t ht) ?_
      by_cases hc : χ t = 0
      · simp [hc]
      by_cases hf : f t = 0
      · simp [hf]
      have hcoef : 4 * χ t * f t ^ 2 / (μ₀ ^ 2 * t ^ 4) ≠ 0 :=
        div_ne_zero
          (mul_ne_zero (mul_ne_zero (by norm_num) hc) (pow_ne_zero 2 hf))
          (by positivity)
      have hh := h t ht (3 / 5) 0 (4 / 5) (by norm_num)
      unfold pureY2m2SecondOrder at hh
      have hh' := (mul_eq_zero.mp hh).resolve_right (by norm_num)
      have hbr := (mul_eq_zero.mp hh').resolve_left hcoef
      rw [hbr, mul_zero]
    have ha : AntitoneOn F (Icc Rc Rstar) :=
      antitone_of_deriv_Icc hFc (fun t ht => ⟨0, hFd t ht, le_rfl⟩)
    have hb : AntitoneOn (fun t => -F t) (Icc Rc Rstar) := by
      refine antitone_of_deriv_Icc hFc.neg ?_
      intro t ht
      exact ⟨-0, (hFd t ht).neg, by simp⟩
    have hz : F Rstar = 0 := by
      simp [F, hf_outer]
    intro r hr
    have hrc : r ∈ Icc Rc Rstar := ⟨hr.1.le, hr.2.le⟩
    have hend : Rstar ∈ Icc Rc Rstar := ⟨hRcR.le, le_rfl⟩
    have hl : F Rstar ≤ F r := ha hrc hend hr.2.le
    have hu : -F Rstar ≤ -F r := hb hrc hend hr.2.le
    have hzero : F r = 0 := by linarith only [hz, hl, hu]
    by_cases hc : χ r = 0
    · simp [hc]
    by_cases hf : f r = 0
    · simp [hf]
    have hr0 : 0 < r := hRc.trans hr.1
    have hn : F r ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero 3 hc) (pow_ne_zero 2 hf))
        (pow_ne_zero 4 hr0.ne')
    exact (hn hzero).elim
  · intro h r hr nx ny nz _
    rcases mul_eq_zero.mp (h r hr) with hc | hf
    · simp [pureY2m2SecondOrder, hc]
    · simp [pureY2m2SecondOrder, hf]

end HallOhmCrustLaw.Theorem2
