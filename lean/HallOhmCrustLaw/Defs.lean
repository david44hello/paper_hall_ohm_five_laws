-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section

/-!
# Shared Definitions for Hall--Ohm Electrodynamics (`HallOhmCrustLaw`)

All mathematical objects, physical operators, Green's kernels, Lyapunov barriers, and spherical
Bessel determinants referenced by the formalization live in this single library file.
-/

noncomputable section

namespace HallOhmCrustLaw

open MeasureTheory Set

/-! ## Section 0: Concrete Three-Dimensional Vector Algebra (`ℝ³`) -/

/-- Three-dimensional Euclidean vector space `ℝ³` represented by coordinate triples. -/
abbrev Vec3 := Fin 3 → ℝ

/-- Squared Euclidean norm `|v|² = v · v` on `ℝ³`. -/
def vnormSq (v : Vec3) : ℝ := dotProduct v v

/-- Euclidean norm `|v| = √(v · v)` on `ℝ³`. -/
def vnorm (v : Vec3) : ℝ := Real.sqrt (vnormSq v)

/-- Predicate that `n ∈ ℝ³` is a unit vector (`|n|² = 1`). -/
def IsUnitVec (n : Vec3) : Prop := vnormSq n = 1

/-- Tangential projection `v_∥ = n × (v × n)` onto the plane orthogonal to unit normal `n`. -/
def tangProj (n v : Vec3) : Vec3 := crossProduct n (crossProduct v n)

/-- Hall electric field `E_H = χ (J × B)`. -/
def hallElectric (χ : ℝ) (J B : Vec3) : Vec3 := χ • crossProduct J B

/-- Electron drift velocity `v_e = -χ J`. -/
def electronVel (χ : ℝ) (J : Vec3) : Vec3 := (-χ) • J

/-! ## Section 1: Lemma 2.1 — Mie Radial Operator, Mode Energies, and Spectral Gap -/

/-- Second-order spherical-harmonic Mie radial Sturm--Liouville operator
`L_ℓ u(r) = -u''(r) + ℓ(ℓ+1) r⁻² u(r)` (Lemma 2.1 and Theorem 5). -/
def mieRadialOp (ℓ : ℕ) (u u'' : ℝ → ℝ) (r : ℝ) : ℝ :=
  -u'' r + ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2) * u r

/-- Poloidal mode energy term `2 μ₀ E_{P,ℓm}` on `[Rc, Rstar]` including the exterior vacuum
Robin boundary term `(ℓ / Rstar) |u(Rstar)|²` (Lemma 2.1). -/
def poloidalModeEnergy (ℓ : ℕ) (Rc Rstar : ℝ) (u u' : ℝ → ℝ) : ℝ :=
  ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) *
    ((∫ r in Rc..Rstar, ((u' r) ^ 2 + ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2) * (u r) ^ 2)) +
      ((ℓ : ℝ) / Rstar) * (u Rstar) ^ 2)

/-- Poloidal mode squared curl norm `‖∇ × B_{P,ℓm}‖²_{L²(Ω)} = ℓ(ℓ+1) ∫ (L_ℓ u)² dr` (Lemma 2.1). -/
def poloidalModeCurlSq (ℓ : ℕ) (Rc Rstar : ℝ) (u u'' : ℝ → ℝ) : ℝ :=
  ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) * (∫ r in Rc..Rstar, (mieRadialOp ℓ u u'' r) ^ 2)

/-- Toroidal mode energy term `2 μ₀ E_{T,ℓm} = ℓ(ℓ+1) ∫ v² dr` on `[Rc, Rstar]` (Lemma 2.1). -/
def toroidalModeEnergy (ℓ : ℕ) (Rc Rstar : ℝ) (v : ℝ → ℝ) : ℝ :=
  ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) * (∫ r in Rc..Rstar, (v r) ^ 2)

/-- Toroidal mode squared curl norm `‖∇ × B_{T,ℓm}‖²_{L²(Ω)}` (Lemma 2.1). -/
def toroidalModeCurlSq (ℓ : ℕ) (Rc Rstar : ℝ) (v v' : ℝ → ℝ) : ℝ :=
  ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) *
    (∫ r in Rc..Rstar, ((v' r) ^ 2 + ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2) * (v r) ^ 2))

/-- Explicit universal Ohmic spectral-gap lower bound `2 η_min / (μ₀ R_*²)` (Eq. 2.5). -/
def spectralGapLower (ηmin μ₀ Rstar : ℝ) : ℝ := 2 * ηmin / (μ₀ * Rstar ^ 2)

/-! ## Section 2: Theorem 1 — Regularized `L¹` Flux Mollifiers, Dipole Ceiling, and Modal Floor -/

/-- Regularized absolute value `A_ε(s) = ∫₀^s σ₁(ξ / ε) dξ` (Theorem 1(a), proof step 3). -/
def regAbs (σ₁ : ℝ → ℝ) (ε s : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..s, σ₁ (ξ / ε)

/-- Auxiliary drift primitive `G_ε(s) = ∫₀^s ξ (σ₁'(ξ / ε) / ε) dξ` (Theorem 1(a), proof step 3). -/
def regDriftAux (σ₁' : ℝ → ℝ) (ε s : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..s, ξ * (σ₁' (ξ / ε) / ε)

/-- Axisymmetric total unsigned surface flux `Φ_tot = 2π R_*² ∫₀^π |B_r(θ)| sin θ dθ` on `S²_{R_*}`. -/
def axisymUnsignedFlux (Rstar : ℝ) (Br : ℝ → ℝ) : ℝ :=
  2 * Real.pi * Rstar ^ 2 * (∫ θ in (0 : ℝ)..Real.pi, |Br θ| * Real.sin θ)

/-- Axisymmetric net signed surface flux `2π R_*² ∫₀^π B_r(θ) sin θ dθ` on `S²_{R_*}`. -/
def axisymNetFlux (Rstar : ℝ) (Br : ℝ → ℝ) : ℝ :=
  2 * Real.pi * Rstar ^ 2 * (∫ θ in (0 : ℝ)..Real.pi, Br θ * Real.sin θ)

/-- Axisymmetric exterior axial dipole moment `m_z = (3 R_* / (2 μ₀)) 2π R_*² ∫₀^π B_r cos θ sin θ dθ`. -/
def axisymDipoleZ (μ₀ Rstar : ℝ) (Br : ℝ → ℝ) : ℝ :=
  (3 * Rstar / (2 * μ₀)) *
    (2 * Real.pi * Rstar ^ 2 * (∫ θ in (0 : ℝ)..Real.pi, Br θ * Real.cos θ * Real.sin θ))

/-- Right-hand side of the finite-`η` space--time Ohmic modal-departure bound (Eq. 3.7). -/
def modalGrowthRHS (Mk lamK T E0 ET : ℝ) : ℝ :=
  Mk * Real.sqrt ((1 - Real.exp (-2 * lamK * T)) / (4 * lamK)) * Real.sqrt (E0 ^ 2 - ET ^ 2)

/-! ## Section 3: Theorem 2 — Conversion Efficiency Ceiling and Toroidal Poisson Bracket -/

/-- Exact algebraic Hall poloidal--toroidal conversion ceiling
`η_Hall(Ha_*) = (√(1 + Ha_*²) - 1) / (√(1 + Ha_*²) + 1)` (Eq. 4.2). -/
def etaHall (Ha : ℝ) : ℝ :=
  (Real.sqrt (1 + Ha ^ 2) - 1) / (Real.sqrt (1 + Ha ^ 2) + 1)

/-- Spherical Poisson bracket `{f, g}_{S²} = (sin θ)⁻¹ (∂_θ f ∂_φ g - ∂_φ f ∂_θ g)` (Eq. 4.5). -/
def spherePoissonCoord (fθ fφ gθ gφ θ : ℝ) : ℝ :=
  (fθ * gφ - fφ * gθ) / Real.sin θ

/-- Surface gradient projection `∇_{S²} f = ∇f - (r̂ · ∇f) r̂` on the unit sphere `S² ⊂ ℝ³`. -/
def sphereGrad (rhat gradf : Vec3) : Vec3 :=
  gradf - (dotProduct rhat gradf) • rhat

/-- Coordinate-free spherical Poisson bracket `r̂ · (∇_{S²} f × ∇_{S²} g)` on `S²`. -/
def spherePoissonVec (rhat gradf gradg : Vec3) : ℝ :=
  dotProduct rhat (crossProduct (sphereGrad rhat gradf) (sphereGrad rhat gradg))

/-- Second-order interior breakout formula for the twisted `ℓ = 1` toroidal mode
`T = f₁(r) n_x + f₂(r) n_z` (Theorem 2(b)(ii)). -/
def twistedL1SecondOrder (μ₀ r χ f₁ f₂ f₁' f₂' nx ny nz : ℝ) : ℝ :=
  (4 * χ ^ 2 / (μ₀ ^ 2 * r ^ 3)) * (f₂ * f₁' - f₁ * f₂') * (f₁ * nx + f₂ * nz) * ny

/-- Second-order interior breakout formula for the pure `Y_{2,-2}` toroidal mode
`T = f(r) n_x n_y` (Theorem 2(b)(ii)). -/
def pureY2m2SecondOrder (μ₀ r χ χ' f f' nx ny nz : ℝ) : ℝ :=
  (4 * χ * f ^ 2 / (μ₀ ^ 2 * r ^ 4)) *
    (2 * r * χ * f' + 3 * r * f * χ' - 4 * χ * f) * (nz * (nx ^ 2 - ny ^ 2))

/-! ## Section 4: Theorem 3 — Reynolds--Orr, Killing Stress, Solid-Ball Dipole, and Crossover -/

/-- Symmetric Maxwell stress tensor `M_{ik}(b) = μ₀⁻¹ (b_i b_k - ½ |b|² δ_{ik})`. -/
def maxwellStress (μ₀ : ℝ) (b : Vec3) (i k : Fin 3) : ℝ :=
  (b i * b k - (1 / 2 : ℝ) * vnormSq b * (if i = k then 1 else 0)) / μ₀

/-- Rigid-body electron rotation field `w(r) = Ω_e × r`. -/
def rigidVel (Ωe r : Vec3) : Vec3 := crossProduct Ωe r

/-- Constant Jacobian matrix `∂_k (Ω_e × r)_i` of the Euclidean Killing field `w(r) = Ω_e × r`. -/
def rigidVelJac (Ωe : Vec3) (i k : Fin 3) : ℝ :=
  crossProduct Ωe (Pi.single k 1) i

/-- Smooth origin-even inhomogeneous resistivity `η(r) = η_c (1 - 3 r² / (5 R_*²))` supporting
an unforced decaying rigid-rotation dipole on the solid ball `B_{R_*}` (Remark 5.1(2)). -/
def solidBallInhomogEta (ηc Rstar r : ℝ) : ℝ :=
  ηc * (1 - 3 * r ^ 2 / (5 * Rstar ^ 2))

/-- Exact decay rate `γ = 6 η_c / (μ₀ R_*²)` of the inhomogeneous solid-ball rigid-rotation
dipole (Remark 5.1(2)). -/
def solidBallDecayRate (ηc μ₀ Rstar : ℝ) : ℝ :=
  6 * ηc / (μ₀ * Rstar ^ 2)

/-- Elementary spherical Bessel function `j₀(x) = sin(x) / x` (for `x > 0`). -/
def sphBesselJ0 (x : ℝ) : ℝ := Real.sin x / x

/-- Elementary spherical Neumann function `y₀(x) = -cos(x) / x` (for `x > 0`). -/
def sphBesselY0 (x : ℝ) : ℝ := -Real.cos x / x

/-- Elementary spherical Bessel function `j₁(x) = sin(x) / x² - cos(x) / x` (for `x > 0`). -/
def sphBesselJ1 (x : ℝ) : ℝ := Real.sin x / x ^ 2 - Real.cos x / x

/-- Elementary spherical Neumann function `y₁(x) = -cos(x) / x² - sin(x) / x` (for `x > 0`). -/
def sphBesselY1 (x : ℝ) : ℝ := -Real.cos x / x ^ 2 - Real.sin x / x

/-- Radial derivative `v_j'(r)` of the toroidal mode function `v_j(r) = r j₁(k r)` (for `k, r > 0`). -/
def toroidalModeDerivJ1 (k r : ℝ) : ℝ :=
  Real.sin (k * r) - Real.sin (k * r) / (k * r) ^ 2 + Real.cos (k * r) / (k * r)

/-- Radial derivative `v_y'(r)` of the toroidal mode function `v_y(r) = r y₁(k r)` (for `k, r > 0`). -/
def toroidalModeDerivY1 (k r : ℝ) : ℝ :=
  -Real.cos (k * r) + Real.cos (k * r) / (k * r) ^ 2 + Real.sin (k * r) / (k * r)

/-- Uniform-`η` `ℓ = 1` poloidal Meissner eigenvalue determinant `j₁(ka) y₀(k) - y₁(ka) j₀(k)`. -/
def poloidalDetL1 (a k : ℝ) : ℝ :=
  sphBesselJ1 (k * a) * sphBesselY0 k - sphBesselY1 (k * a) * sphBesselJ0 k

/-- Reduced `ℓ = 1` poloidal eigenvalue equation `sin(k(1-a)) + a k cos(k(1-a))`. -/
def poloidalReduced (a k : ℝ) : ℝ :=
  Real.sin (k * (1 - a)) + a * k * Real.cos (k * (1 - a))

/-- Monotone phase function `Φ(a, k) = k (1 - a) + arctan(a k)` selecting the fundamental
poloidal branch `k_P(a) ∈ (π, π/(1-a))` via `Φ(a, k_P(a)) = π` (Remark 5.2). -/
def poloidalPhaseFn (a k : ℝ) : ℝ :=
  k * (1 - a) + Real.arctan (a * k)

/-- Uniform-`η` `ℓ = 1` toroidal Meissner eigenvalue determinant `v_j'(a) y₁(k) - v_y'(a) j₁(k)`. -/
def toroidalDetL1 (a k : ℝ) : ℝ :=
  toroidalModeDerivJ1 k a * sphBesselY1 k - toroidalModeDerivY1 k a * sphBesselJ1 k

/-! ## Section 5: Theorem 4 — Energy--Helicity Survival Floor, Barrier, and `𝕋³_L` Bound -/

/-- Universal closed-domain energy--helicity survival floor (Eq. 6.2). -/
def unconstrainedFloor (χ₀ τ : ℝ) : ℝ :=
  (χ₀ - Real.sqrt (τ * (1 + τ - χ₀ ^ 2))) / (1 + τ)

/-- Switching time `τ_sw(χ₀) = (√(2(1 - χ₀)) - (1 - χ₀)) / 2` between Regimes A and B (Eq. 6.3). -/
def tauSw (χ₀ : ℝ) : ℝ :=
  (Real.sqrt (2 * (1 - χ₀)) - (1 - χ₀)) / 2

/-- Finite-time extinction horizon `τ_kill(χ₀)` for `χ₀ ∈ [0, 1)` (Eq. 6.3). -/
def tauKill (χ₀ : ℝ) : ℝ :=
  if χ₀ ≤ 1 / 2 then χ₀ ^ 2 else (1 / 4 : ℝ) + (1 / 2 : ℝ) * Real.log (1 / (2 * (1 - χ₀)))

/-- Elementary `C¹` Lyapunov barrier `W_c(y)` (Proof of Theorem 4, Step 3). -/
def barrierW (c y : ℝ) : ℝ :=
  if y ≤ c then y ^ 2 / (4 * c)
  else y - (c / 2) * Real.log (y / c) - (3 / 4 : ℝ) * c

/-- Strictly increasing barrier transform `g_c(y) = y - W_c(y)` (Proof of Theorem 4, Step 3). -/
def barrierG (c y : ℝ) : ℝ := y - barrierW c y

/-- Left-hand side `e^{-2(τ - s)} (1 - 2s - √(1 - 4s))` of the coupled root equation (Eq. 6.5). -/
def coupledRootLHS (τ s : ℝ) : ℝ :=
  Real.exp (-2 * (τ - s)) * (1 - 2 * s - Real.sqrt (1 - 4 * s))

/-- Coupled survival floor formula `e^{-2(τ - s)} √(1 - 4s)` (Eq. 6.4). -/
def coupledFloorAt (τ s : ℝ) : ℝ :=
  Real.exp (-2 * (τ - s)) * Real.sqrt (1 - 4 * s)

/-- Discrete-spectrum `𝕋³_L` mode-gap lower bound `g(χ₀, τ) = e^{-2τ} (χ₀ - 2^{-1/2}) / (1 - 2^{-1/2})`. -/
def torusModeGapFloor (χ₀ τ : ℝ) : ℝ :=
  Real.exp (-2 * τ) * (χ₀ - 1 / Real.sqrt 2) / (1 - 1 / Real.sqrt 2)

/-- Late-time crossover `τ_* = ½ ln(1 + 2^{-1/2}) ≈ 0.2674` where `g(χ₀, τ)` exceeds `y_*(χ₀, τ)`
as `χ₀ → 1⁻` on `𝕋³_L` (Remark 6.1). -/
def torusCrossoverTau : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + 1 / Real.sqrt 2)

/-- An admissible piecewise-differentiable scalar energy--helicity relaxation trajectory `(y, h)`
on `[0, T]` with at most finitely many switching points `breaks` and dimensionless dissipation rate
`q = -y'` obeying the universal relaxation constraints `q ≥ 2y`, `|h'| ≤ √(2 q y)`, and `|h| ≤ y`
(Theorem 4(b)). -/
structure AdmissibleScalarTraj (χ₀ T : ℝ) where
  y : ℝ → ℝ
  h : ℝ → ℝ
  q : ℝ → ℝ
  h' : ℝ → ℝ
  breaks : Finset ℝ
  y_zero : y 0 = 1
  h_zero : h 0 = χ₀
  y_cont : ContinuousOn y (Icc 0 T)
  h_cont : ContinuousOn h (Icc 0 T)
  y_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ y s
  h_le_y : ∀ s ∈ Icc 0 T, |h s| ≤ y s
  y_deriv : ∀ s ∈ Ioo 0 T, s ∉ breaks → HasDerivAt y (-q s) s
  h_deriv : ∀ s ∈ Ioo 0 T, s ∉ breaks → HasDerivAt h (h' s) s
  q_ge : ∀ s ∈ Ioo 0 T, s ∉ breaks → 2 * y s ≤ q s
  h'_bound : ∀ s ∈ Ioo 0 T, s ∉ breaks → |h' s| ≤ Real.sqrt (2 * q s * y s)

/-! ## Section 6: Theorem 5 — Meissner Green's Kernel, Heating Floor, and Core Penetration -/

/-- Meissner Green's kernel `φ_ℓ(r) = r^{ℓ+1} - R_c^{2ℓ+1} r^{-ℓ}` solving `L_ℓ φ_ℓ = 0`
with `φ_ℓ(R_c) = 0` (Eq. 7.2). -/
def meissnerKernel (ℓ : ℕ) (Rc r : ℝ) : ℝ :=
  r ^ (ℓ + 1) - Rc ^ (2 * ℓ + 1) * r ^ (-(ℓ : ℤ))

/-- Analytical first radial derivative `φ_ℓ'(r) = (ℓ+1) r^ℓ + ℓ R_c^{2ℓ+1} r^{-ℓ-1}`. -/
def meissnerKernelDeriv (ℓ : ℕ) (Rc r : ℝ) : ℝ :=
  ((ℓ : ℝ) + 1) * r ^ ℓ + (ℓ : ℝ) * Rc ^ (2 * ℓ + 1) * r ^ (-(ℓ : ℤ) - 1)

/-- Weighted shell resistance integral `𝓘_ℓ[η; R_c, R_*] = ∫_{R_c}^{R_*} φ_ℓ(r)² / η(r) dr` (Eq. 7.2). -/
def resistanceIntegral (ℓ : ℕ) (η : ℝ → ℝ) (Rc Rstar : ℝ) : ℝ :=
  ∫ r in Rc..Rstar, (meissnerKernel ℓ Rc r) ^ 2 / η r

/-- Uniform-conductivity dipole geometry factor `I₁ = ∫_{R_c}^{R_*} φ₁(r)² dr` (Eq. 7.2). -/
def dipoleGeomFactor (Rc Rstar : ℝ) : ℝ :=
  ∫ r in Rc..Rstar, (meissnerKernel 1 Rc r) ^ 2

/-- Meissner-confined single-multipole Ohmic heating floor `Q_{ℓm}^{min}` (Eq. 7.3). -/
def modeMinHeating (ℓ : ℕ) (μ₀ Rc Rstar : ℝ) (η : ℝ → ℝ) (Blm : ℝ) : ℝ :=
  ((2 * (ℓ : ℝ) + 1) ^ 2 * Rstar ^ (2 * ℓ + 4)) /
    ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * μ₀ ^ 2 * resistanceIntegral ℓ η Rc Rstar) * Blm ^ 2

/-- Two-interface penetrating single-multipole Ohmic heating floor (Eq. 7.7 summand). -/
def modePenMinHeating (ℓ : ℕ) (μ₀ Rc Rstar : ℝ) (η : ℝ → ℝ) (BlmStar BlmCore : ℝ) : ℝ :=
  ((2 * (ℓ : ℝ) + 1) ^ 2) /
    ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * μ₀ ^ 2 * resistanceIntegral ℓ η Rc Rstar) *
    (Rstar ^ (ℓ + 2) * BlmStar - Rc ^ (ℓ + 2) * BlmCore) ^ 2

/-- Exterior dipole Meissner Ohmic heating floor `Q_dip^{min}` in SI units (Eq. 7.5). -/
def dipoleMinHeating (μ₀ Rc Rstar Bp : ℝ) (η : ℝ → ℝ) : ℝ :=
  6 * Real.pi * Rstar ^ 6 * Bp ^ 2 / (μ₀ ^ 2 * resistanceIntegral 1 η Rc Rstar)

/-- Penetrating dipole minimum heating `Q_dip^{min,pen} = (3 / (2π 𝓘₁)) |m_surf - m_core|²` (Eq. 7.9). -/
def dipolePenMinHeating (Rc Rstar : ℝ) (η : ℝ → ℝ) (msurf mcore : Vec3) : ℝ :=
  3 / (2 * Real.pi * resistanceIntegral 1 η Rc Rstar) * vnormSq (msurf - mcore)

/-- Exact uniform-`η` crust-to-full-sphere dipole heating amplification ratio (Eq. 7.6). -/
def thinCrustAmpRatio (Rc Rstar : ℝ) : ℝ :=
  Rstar ^ 6 /
    ((Rstar - Rc) ^ 3 * (Rstar ^ 3 + 3 * Rstar ^ 2 * Rc + 6 * Rstar * Rc ^ 2 + 5 * Rc ^ 3))

/-- Explicit radially structured internal `ℓ = 1` excess-dipole witness
`δu(r) = (r - R_c)³ (R_* - r)²` vanishing with zero outer derivative (Theorem 5(c)(iii)). -/
def excessDipoleWitness (Rc Rstar r : ℝ) : ℝ :=
  (r - Rc) ^ 3 * (Rstar - r) ^ 2

end HallOhmCrustLaw
