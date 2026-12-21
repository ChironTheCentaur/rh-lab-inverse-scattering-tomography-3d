/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
public import MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
public import MathlibExt.MeasureTheory.Geometry.SphericalCoordinates

/-!
# Multi-Frequency Born & 3D Nonlinear Schrödinger Backscattering Uniqueness

This module formalizes the **Inverse Backscattering Problem** for the Schrödinger operator
`(-Δ + q) u = k² u` (monostatic scattering data `B_q(k, θ) = A_q(k, -θ, θ)` with observation
direction `ω = -θ` across frequencies `k > 0` and directions `θ ∈ S^{d-1}`):

1. **Section 1 — Multi-Frequency Born Backscattering (`∀ d ≥ 1`):**
   - Exact Fourier-slice identity `bornBackscatter d q k θ = -𝓕 q (-(k / π) • θ)`.
   - Exact closed-form inversion `bornBackscatterRecon d (bornBackscatter d q) = q` for every
     continuous `q ∈ L¹(ℝᵈ)` with `𝓕 q ∈ L¹(ℝᵈ)`.
   - Exact Plancherel `L²` isometry (`constant = 1`), isometric Lipschitz stability, and uniqueness.
   - Finite-band Sobolev stability (`k ∈ (0, k_max]`) and **Limited-Band, Limited-Aperture Born
     Backscattering Uniqueness** (`∀ d ≥ 1`, via Paley–Wiener analytic continuation along rays from
     any nonempty frequency band `(k₀, k₁)` and any nonempty open cone of look directions).
2. **Section 2 — 3D Axis-Aligned Spherical Coordinates & Single-Direction Radial Born Inversion:**
   - Explicit Householder linear isometry `Q : R3 ≃ₗᵢ[ℝ] R3` mapping `e₃ ↦ θ` for any unit `θ`,
     lifting `SphericalCoordinates.integral_comp_spherical_symm` to an arbitrary polar axis `θ`.
   - Exact 3D radial Born sine-transform identity
     `bornBackscatter 3 q k θ = -(2π / k) ∫_0^R r q₀(r) sin(2 k r) dr`.
   - **Single-direction** radial Born `L²` isometry (`∫_0^∞ k² |B_q(k, θ₀)|² dk = (π²/4) ‖q‖₂²`),
     uniqueness, and closed-form reconstruction from ONE fixed look direction `θ₀ ∈ S²`.
3. **Section 3 — Exact 3D Nonlinear Schrödinger Lippmann–Schwinger Backscattering:**
   - Frequency-independent 3D Schrödinger volume operator `schrodingerVolumeOp k` with exact
     uniform bound `‖T_{k, q}‖ ≤ √(R / (2π)) ‖q‖₂` across ALL `k ∈ ℝ`.
   - Uniform-in-frequency Lippmann–Schwinger solvability, uniqueness, convergent Born series,
     exact uniform quadratic Lipschitz bound on the nonlinear multiple-scattering remainder
     `R_q^nl(k, θ) = B_q^nl(k, θ) - B_q^Born(k, θ)`, and rotational covariance (radial potentials
     have angle-independent nonlinear backscattering amplitude).
4. **Section 4 — High-Frequency `O(1/|k|)` Nonlinear-to-Born Asymptotics & Eskin–Ralston / Stefanov
   Small-Potential Nonlinear Backscattering Uniqueness & Lipschitz Stability:**
   - Exact spherical-IBP high-frequency Green–plane-wave estimate
     `‖∫_{B_R} G_k(x - y) q(x) e^{i k ⟨x, θ⟩} dx‖ ≤ (2 R M₀ + π R² M₁) / |k|` for every `C¹`
     potential supported in `closedBall 0 R`.
   - Full infinite-series high-frequency asymptotic
     `‖B_q^nl(k, θ) - B_q^Born(k, θ)‖ ≤ C(R, q) / |k|` for all `k ≠ 0` and unit `θ ∈ S²`.
   - Exact Eskin–Ralston / Stefanov small-potential nonlinear backscattering Lipschitz stability &
     uniqueness on frequency-visible classes, plus unconditional Sobolev high-frequency nonlinear
     stability without any visibility assumption.
5. **Section 5 — Unified Capstone (`backscattering_uniqueness_capstone`).**
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Real
open scoped BigOperators FourierTransform InnerProductSpace ENNReal ComplexConjugate
  Interval SchwartzMap

open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.MeasureTheory.Geometry.SphericalCoordinatesWanted

namespace MathlibExt.Analysis.Scattering.BackscatteringUniqueness

/-- Ambient `d`-dimensional Euclidean space `ℝᵈ`. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ## Section 1: Multi-Frequency Born Backscattering (`∀ d ≥ 1`) -/

section BornBackscattering

/-- First-Born (linearized) monostatic backscattering amplitude at frequency `k` and incident
direction `θ` (observation direction `ω = -θ`):
$$B_q^{\mathrm{Born}}(k, \theta)
  = -\int_{\mathbb{R}^d} e^{2 i k \langle x, \theta\rangle} q(x)\,dx.$$ -/
def bornBackscatter (d : ℕ) (q : Rd d → ℂ) (k : ℝ) (θ : Rd d) : ℂ :=
  -∫ x : Rd d, Complex.exp (Complex.I * ((2 * k * ⟪x, θ⟫_ℝ : ℝ) : ℂ)) * q x

/-- Pullback of backscattering data `B(k, θ)` to momentum space `ξ ∈ ℝᵈ` via the backscattering
parametrization `k(ξ) = π ‖ξ‖`, `θ(ξ) = -‖ξ‖⁻¹ • ξ` (`0` at `ξ = 0`). -/
def backscatterToFourier (d : ℕ) (B : ℝ → Rd d → ℂ) (ξ : Rd d) : ℂ :=
  if ξ = 0 then 0 else -B (π * ‖ξ‖) (-(‖ξ‖⁻¹ • ξ))

/-- Closed-form multi-frequency Born backscattering reconstruction operator on `ℝᵈ`:
$$(\mathcal{R}_{\mathrm{BS}} B)(x) = \mathcal{F}^{-1}\!\big(\xi \mapsto
  -B(\pi\|\xi\|, -\|\xi\|^{-1}\xi)\big)(x).$$ -/
def bornBackscatterRecon (d : ℕ) (B : ℝ → Rd d → ℂ) (x : Rd d) : ℂ :=
  𝓕⁻ (backscatterToFourier d B) x

/-- **Exact Born Backscattering Fourier-Slice Identity (`∀ d`):**
`bornBackscatter d q k θ = -𝓕 q (-(k / π) • θ)`. -/
theorem bornBackscatter_eq_neg_fourier (d : ℕ) (q : Rd d → ℂ) (k : ℝ) (θ : Rd d) :
    bornBackscatter d q k θ = -𝓕 q (-(k / π) • θ) := by
  unfold bornBackscatter
  rw [Real.fourier_eq']
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [smul_eq_mul]
  congr 2
  rw [inner_smul_right]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-- **Exact Momentum-Space Recovery from Born Backscattering (`∀ ξ ≠ 0`):**
for every nonzero wavevector `ξ ∈ ℝᵈ`, the unit direction `θ(ξ) = -‖ξ‖⁻¹ • ξ` and positive
wavenumber `k(ξ) = π ‖ξ‖` satisfy `𝓕 q ξ = -bornBackscatter d q (π ‖ξ‖) (-‖ξ‖⁻¹ • ξ)`. -/
theorem fourier_eq_neg_bornBackscatter (d : ℕ) (q : Rd d → ℂ) {ξ : Rd d} (hξ : ξ ≠ 0) :
    𝓕 q ξ = -bornBackscatter d q (π * ‖ξ‖) (-(‖ξ‖⁻¹ • ξ)) := by
  rw [bornBackscatter_eq_neg_fourier, neg_neg]
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  rw [smul_neg, neg_smul, neg_neg, smul_smul]
  have hmul : π * ‖ξ‖ / π * ‖ξ‖⁻¹ = 1 := by field_simp [Real.pi_ne_zero, hn]
  rw [hmul, one_smul]

lemma backscatterToFourier_born_ae_eq (d : ℕ) (hd : 1 ≤ d) (q : Rd d → ℂ) :
    backscatterToFourier d (bornBackscatter d q) =ᵐ[volume] 𝓕 q := by
  have hzero : (volume : Measure (Rd d)) {(0 : Rd d)} = 0 := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact measure_singleton (0 : Rd d)
  have hne : ∀ᵐ ξ : Rd d ∂volume, ξ ≠ 0 := ae_iff.mpr (by simpa using hzero)
  filter_upwards [hne] with ξ hξ
  unfold backscatterToFourier
  simp only [hξ, ↓reduceIte]
  exact (fourier_eq_neg_bornBackscatter d q hξ).symm

/-- **Closed-Form Multi-Frequency Born Backscattering Inversion (`∀ d ≥ 1`):**
for every continuous `q ∈ L¹(ℝᵈ)` with `𝓕 q ∈ L¹(ℝᵈ)`, the explicit reconstruction formula
`bornBackscatterRecon` recovers `q(x)` identically at every point `x ∈ ℝᵈ`. -/
theorem bornBackscatter_exact_inversion (d : ℕ) (hd : 1 ≤ d) {q : Rd d → ℂ}
    (hq_cont : Continuous q) (hq_int : Integrable q volume) (hFq_int : Integrable (𝓕 q) volume)
    (x : Rd d) :
    bornBackscatterRecon d (bornBackscatter d q) x = q x := by
  unfold bornBackscatterRecon
  have hae : backscatterToFourier d (bornBackscatter d q) =ᵐ[volume] 𝓕 q :=
    backscatterToFourier_born_ae_eq d hd q
  have hcongr : 𝓕⁻ (backscatterToFourier d (bornBackscatter d q)) x = 𝓕⁻ (𝓕 q) x := by
    rw [Real.fourierInv_eq, Real.fourierInv_eq]
    refine integral_congr_ae ?_
    filter_upwards [hae] with ξ hξ
    rw [hξ]
  rw [hcongr]
  exact congrFun (hq_cont.fourierInv_fourier_eq hq_int hFq_int) x

/-- **Exact Plancherel `L²` Isometry for Multi-Frequency Born Backscattering (`∀ d ≥ 1`):**
$$\int_{\mathbb{R}^d} \|B_q^{\mathrm{Born}}(\pi\|\xi\|, -\|\xi\|^{-1}\xi)\|^2\,d\xi
  = \int_{\mathbb{R}^d} \|q(x)\|^2\,dx.$$ -/
theorem bornBackscatter_L2_isometry (d : ℕ) (hd : 1 ≤ d) {q : Rd d → ℂ}
    (hq1 : Integrable q volume) (hq2 : MemLp q 2 volume) :
    ∫ ξ : Rd d, ‖backscatterToFourier d (bornBackscatter d q) ξ‖ ^ 2 =
      ∫ x : Rd d, ‖q x‖ ^ 2 := by
  have hae := backscatterToFourier_born_ae_eq d hd q
  have hcongr : ∫ ξ : Rd d, ‖backscatterToFourier d (bornBackscatter d q) ξ‖ ^ 2 =
      ∫ ξ : Rd d, ‖𝓕 q ξ‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with ξ hξ
    rw [hξ]
  rw [hcongr]
  exact integral_norm_sq_fourier_eq hq1 hq2

/-- **Isometric Lipschitz `L²` Stability for Multi-Frequency Born Backscattering (`∀ d ≥ 1`):**
the multi-frequency linearized backscattering map is an exact `L²` isometry (stability constant
equal to `1`). -/
theorem bornBackscatter_L2_stability (d : ℕ) (hd : 1 ≤ d) {q₁ q₂ : Rd d → ℂ}
    (hq₁1 : Integrable q₁ volume) (hq₁2 : MemLp q₁ 2 volume)
    (hq₂1 : Integrable q₂ volume) (hq₂2 : MemLp q₂ 2 volume) :
    ∫ x : Rd d, ‖q₁ x - q₂ x‖ ^ 2 =
      ∫ ξ : Rd d,
        ‖backscatterToFourier d (bornBackscatter d q₁) ξ -
          backscatterToFourier d (bornBackscatter d q₂) ξ‖ ^ 2 := by
  have hlin : ∀ ξ : Rd d,
      backscatterToFourier d (bornBackscatter d (fun x => q₁ x - q₂ x)) ξ =
        backscatterToFourier d (bornBackscatter d q₁) ξ -
          backscatterToFourier d (bornBackscatter d q₂) ξ := fun ξ => by
    unfold backscatterToFourier
    split_ifs with hξ
    · simp
    · unfold bornBackscatter
      have heq : (fun x : Rd d =>
            Complex.exp (Complex.I * ((2 * (π * ‖ξ‖) * ⟪x, -(‖ξ‖⁻¹ • ξ)⟫_ℝ : ℝ) : ℂ)) *
              (q₁ x - q₂ x)) =
          fun x : Rd d =>
            Complex.exp (Complex.I * ((2 * (π * ‖ξ‖) * ⟪x, -(‖ξ‖⁻¹ • ξ)⟫_ℝ : ℝ) : ℂ)) * q₁ x -
            Complex.exp (Complex.I * ((2 * (π * ‖ξ‖) * ⟪x, -(‖ξ‖⁻¹ • ξ)⟫_ℝ : ℝ) : ℂ)) * q₂ x := by
        funext x; ring
      have hphase_c : Continuous (fun x : Rd d =>
          Complex.exp (Complex.I * ((2 * (π * ‖ξ‖) * ⟪x, -(‖ξ‖⁻¹ • ξ)⟫_ℝ : ℝ) : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_id.inner continuous_const))))
      have hi1 : Integrable (fun x : Rd d =>
          Complex.exp (Complex.I * ((2 * (π * ‖ξ‖) * ⟪x, -(‖ξ‖⁻¹ • ξ)⟫_ℝ : ℝ) : ℂ)) * q₁ x) := by
        refine hq₁1.norm.mono' (hphase_c.aestronglyMeasurable.mul hq₁1.aestronglyMeasurable)
          (Eventually.of_forall fun x => ?_)
        rw [norm_mul]
        have hexp : ‖Complex.exp (Complex.I *
            ((2 * (π * ‖ξ‖) * ⟪x, -(‖ξ‖⁻¹ • ξ)⟫_ℝ : ℝ) : ℂ))‖ = 1 := by
          have ha : Complex.I * ((2 * (π * ‖ξ‖) * ⟪x, -(‖ξ‖⁻¹ • ξ)⟫_ℝ : ℝ) : ℂ) =
              ((2 * (π * ‖ξ‖) * ⟪x, -(‖ξ‖⁻¹ • ξ)⟫_ℝ : ℝ) : ℂ) * Complex.I := by ring
          rw [ha, Complex.norm_exp_ofReal_mul_I]
        rw [hexp, one_mul]
      have hi2 : Integrable (fun x : Rd d =>
          Complex.exp (Complex.I * ((2 * (π * ‖ξ‖) * ⟪x, -(‖ξ‖⁻¹ • ξ)⟫_ℝ : ℝ) : ℂ)) * q₂ x) := by
        refine hq₂1.norm.mono' (hphase_c.aestronglyMeasurable.mul hq₂1.aestronglyMeasurable)
          (Eventually.of_forall fun x => ?_)
        rw [norm_mul]
        have hexp : ‖Complex.exp (Complex.I *
            ((2 * (π * ‖ξ‖) * ⟪x, -(‖ξ‖⁻¹ • ξ)⟫_ℝ : ℝ) : ℂ))‖ = 1 := by
          have ha : Complex.I * ((2 * (π * ‖ξ‖) * ⟪x, -(‖ξ‖⁻¹ • ξ)⟫_ℝ : ℝ) : ℂ) =
              ((2 * (π * ‖ξ‖) * ⟪x, -(‖ξ‖⁻¹ • ξ)⟫_ℝ : ℝ) : ℂ) * Complex.I := by ring
          rw [ha, Complex.norm_exp_ofReal_mul_I]
        rw [hexp, one_mul]
      rw [heq, integral_sub hi1 hi2]
      ring
  have hiso := bornBackscatter_L2_isometry d hd (hq₁1.sub hq₂1) (hq₁2.sub hq₂2)
  change ∫ x : Rd d, ‖(q₁ - q₂) x‖ ^ 2 = _
  rw [← hiso]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  change ‖backscatterToFourier d (bornBackscatter d (fun x => q₁ x - q₂ x)) ξ‖ ^ 2 = _
  rw [hlin ξ]

/-- **Multi-Frequency Born Backscattering Uniqueness (`∀ d ≥ 1`):**
if two potentials `q₁, q₂ ∈ L¹ ∩ L²(ℝᵈ)` have identical Born backscattering data for all
`k > 0` and unit `θ ∈ S^{d-1}`, then `q₁ =ᵐ[volume] q₂` (and `q₁ = q₂` if continuous). -/
theorem bornBackscatter_uniqueness (d : ℕ) (hd : 1 ≤ d) {q₁ q₂ : Rd d → ℂ}
    (hq₁1 : Integrable q₁ volume) (hq₁2 : MemLp q₁ 2 volume)
    (hq₂1 : Integrable q₂ volume) (hq₂2 : MemLp q₂ 2 volume)
    (heq : ∀ (k : ℝ) (θ : Rd d), 0 < k → ‖θ‖ = 1 →
      bornBackscatter d q₁ k θ = bornBackscatter d q₂ k θ) :
    q₁ =ᵐ[volume] q₂ := by
  have h0 : ∫ x : Rd d, ‖q₁ x - q₂ x‖ ^ 2 = 0 := by
    rw [bornBackscatter_L2_stability d hd hq₁1 hq₁2 hq₂1 hq₂2]
    have hpt : ∀ ξ : Rd d,
        backscatterToFourier d (bornBackscatter d q₁) ξ -
          backscatterToFourier d (bornBackscatter d q₂) ξ = 0 := fun ξ => by
      unfold backscatterToFourier
      split_ifs with hξ
      · simp
      · have hk : 0 < π * ‖ξ‖ := mul_pos Real.pi_pos (norm_pos_iff.mpr hξ)
        have hθ : ‖-(‖ξ‖⁻¹ • ξ)‖ = 1 := by
          rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
        rw [heq (π * ‖ξ‖) (-(‖ξ‖⁻¹ • ξ)) hk hθ, sub_self]
    simp [hpt]
  have hint_sq : Integrable (fun x : Rd d => ‖q₁ x - q₂ x‖ ^ 2) volume :=
    (hq₁2.sub hq₂2).norm.integrable_sq
  have hae_sq : (fun x : Rd d => ‖q₁ x - q₂ x‖ ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_sq).mp h0
  filter_upwards [hae_sq] with x hx
  have hnorm0 : ‖q₁ x - q₂ x‖ = 0 := sq_eq_zero_iff.mp hx
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- **Finite-Band Multi-Frequency Born Backscattering Sobolev Stability (`∀ d ≥ 1`):**
measuring backscattering only on `k ∈ (0, k_max]` (`‖ξ‖ ≤ k_max / π`) recovers `q₁ - q₂` in `L²`
up to the explicit Sobolev tail `(π / k_max)^{2s} S²`. -/
theorem bornBackscatter_bandlimited_sobolev_stability (d : ℕ) (hd : 1 ≤ d)
    {q₁ q₂ : Rd d → ℂ} (hq₁1 : Integrable q₁ volume) (hq₁2 : MemLp q₁ 2 volume)
    (hq₂1 : Integrable q₂ volume) (hq₂2 : MemLp q₂ 2 volume)
    {k_max s S : ℝ} (hk : 0 < k_max) (hs : 0 < s)
    (hsob_int : Integrable (fun ξ : Rd d => ‖ξ‖ ^ (2 * s) * ‖𝓕 (fun x => q₁ x - q₂ x) ξ‖ ^ 2))
    (hsob : ∫ ξ : Rd d, ‖ξ‖ ^ (2 * s) * ‖𝓕 (fun x => q₁ x - q₂ x) ξ‖ ^ 2 ≤ S ^ 2) :
    ∫ x : Rd d, ‖q₁ x - q₂ x‖ ^ 2 ≤
      (∫ ξ in closedBall (0 : Rd d) (k_max / π),
        ‖backscatterToFourier d (bornBackscatter d q₁) ξ -
          backscatterToFourier d (bornBackscatter d q₂) ξ‖ ^ 2) +
      (π / k_max) ^ (2 * s) * S ^ 2 := by
  set dq : Rd d → ℂ := fun x => q₁ x - q₂ x
  have hdq1 : Integrable dq volume := hq₁1.sub hq₂1
  have hdq2 : MemLp dq 2 volume := hq₁2.sub hq₂2
  have hF_sq_int : Integrable (fun ξ : Rd d => ‖𝓕 dq ξ‖ ^ 2) volume :=
    (memLp_two_fourier hdq1 hdq2).norm.integrable_sq
  set B : Set (Rd d) := closedBall (0 : Rd d) (k_max / π)
  have hsplit : ∫ ξ : Rd d, ‖𝓕 dq ξ‖ ^ 2 =
      (∫ ξ in B, ‖𝓕 dq ξ‖ ^ 2) + ∫ ξ in Bᶜ, ‖𝓕 dq ξ‖ ^ 2 :=
    (integral_add_compl isClosed_closedBall.measurableSet hF_sq_int).symm
  rw [← integral_norm_sq_fourier_eq hdq1 hdq2, hsplit]
  have hB_eq : ∫ ξ in B, ‖𝓕 dq ξ‖ ^ 2 =
      ∫ ξ in B, ‖backscatterToFourier d (bornBackscatter d q₁) ξ -
        backscatterToFourier d (bornBackscatter d q₂) ξ‖ ^ 2 := by
    have hae1 := ae_restrict_of_ae (s := B) (backscatterToFourier_born_ae_eq d hd q₁)
    have hae2 := ae_restrict_of_ae (s := B) (backscatterToFourier_born_ae_eq d hd q₂)
    have hF_sub : ∀ ξ : Rd d, 𝓕 dq ξ = 𝓕 q₁ ξ - 𝓕 q₂ ξ := fun ξ => by
      rw [Real.fourier_eq', Real.fourier_eq', Real.fourier_eq']
      simp only [smul_eq_mul]
      have hphase_c : Continuous (fun x : Rd d =>
          Complex.exp (((-2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
      have h1 : Integrable (fun x : Rd d =>
          Complex.exp (((-2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * q₁ x) volume :=
        hq₁1.norm.mono' (hphase_c.aestronglyMeasurable.mul hq₁1.aestronglyMeasurable)
          (Eventually.of_forall fun x => by
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
      have h2 : Integrable (fun x : Rd d =>
          Complex.exp (((-2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * q₂ x) volume :=
        hq₂1.norm.mono' (hphase_c.aestronglyMeasurable.mul hq₂1.aestronglyMeasurable)
          (Eventually.of_forall fun x => by
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
      simpa only [dq, mul_sub] using integral_sub h1 h2
    refine integral_congr_ae ?_
    filter_upwards [hae1, hae2] with ξ h1 h2
    rw [hF_sub ξ, h1, h2]
  have htail : ∫ ξ in Bᶜ, ‖𝓕 dq ξ‖ ^ 2 ≤ (π / k_max) ^ (2 * s) * S ^ 2 := by
    have hρ_pos : 0 < k_max / π := div_pos hk Real.pi_pos
    have hpt : ∀ ξ ∈ Bᶜ, ‖𝓕 dq ξ‖ ^ 2 ≤
        (π / k_max) ^ (2 * s) * (‖ξ‖ ^ (2 * s) * ‖𝓕 dq ξ‖ ^ 2) := fun ξ hξ => by
      rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hξ
      have hpow_le : (k_max / π) ^ (2 * s) ≤ ‖ξ‖ ^ (2 * s) :=
        Real.rpow_le_rpow hρ_pos.le hξ.le (by positivity)
      have hinv : (π / k_max) ^ (2 * s) * (k_max / π) ^ (2 * s) = 1 := by
        rw [← Real.mul_rpow (by positivity) hρ_pos.le]
        have h1 : π / k_max * (k_max / π) = 1 := by field_simp [Real.pi_ne_zero, hk.ne']
        rw [h1, Real.one_rpow]
      have h1 : 1 ≤ (π / k_max) ^ (2 * s) * ‖ξ‖ ^ (2 * s) := by
        calc (1 : ℝ) = (π / k_max) ^ (2 * s) * (k_max / π) ^ (2 * s) := hinv.symm
          _ ≤ (π / k_max) ^ (2 * s) * ‖ξ‖ ^ (2 * s) :=
              mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg (by positivity) _)
      calc ‖𝓕 dq ξ‖ ^ 2 = 1 * ‖𝓕 dq ξ‖ ^ 2 := (one_mul _).symm
        _ ≤ ((π / k_max) ^ (2 * s) * ‖ξ‖ ^ (2 * s)) * ‖𝓕 dq ξ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = (π / k_max) ^ (2 * s) * (‖ξ‖ ^ (2 * s) * ‖𝓕 dq ξ‖ ^ 2) := by ring
    calc ∫ ξ in Bᶜ, ‖𝓕 dq ξ‖ ^ 2
        ≤ ∫ ξ in Bᶜ, (π / k_max) ^ (2 * s) * (‖ξ‖ ^ (2 * s) * ‖𝓕 dq ξ‖ ^ 2) := by
          refine setIntegral_mono_on hF_sq_int.integrableOn
            (hsob_int.const_mul _).integrableOn isClosed_closedBall.measurableSet.compl hpt
      _ = (π / k_max) ^ (2 * s) * ∫ ξ in Bᶜ, ‖ξ‖ ^ (2 * s) * ‖𝓕 dq ξ‖ ^ 2 :=
          integral_const_mul _ _
      _ ≤ (π / k_max) ^ (2 * s) * ∫ ξ : Rd d, ‖ξ‖ ^ (2 * s) * ‖𝓕 dq ξ‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
          exact setIntegral_le_integral hsob_int
            (Eventually.of_forall fun ξ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
              (sq_nonneg _))
      _ ≤ (π / k_max) ^ (2 * s) * S ^ 2 :=
          mul_le_mul_of_nonneg_left hsob (Real.rpow_nonneg (by positivity) _)
  rw [hB_eq]
  linarith

/-- Helper: Paley–Wiener slice analyticity of `z ↦ ∫ x, exp(-2π i (⟨p, x⟩ + z ⟨v, x⟩)) q(x) dx`
for any compactly supported `q ∈ L¹(ℝᵈ)`. -/
private lemma entire_fourier_line {d : ℕ} {R : ℝ} (hR : 0 ≤ R) {q : Rd d → ℂ}
    (hq_int : Integrable q volume)
    (hq_supp : q =ᵐ[volume.restrict (closedBall (0 : Rd d) R)ᶜ] 0)
    (p v : Rd d) :
    Differentiable ℂ (fun z : ℂ =>
      ∫ x : Rd d, Complex.exp ((-(2 * π : ℝ) : ℂ) * Complex.I *
        ((⟪p, x⟫_ℝ : ℂ) + z * (⟪v, x⟫_ℝ : ℂ))) * q x) := by
  set F : ℂ → Rd d → ℂ := fun z x =>
    Complex.exp ((-(2 * π : ℝ) : ℂ) * Complex.I * ((⟪p, x⟫_ℝ : ℂ) + z * (⟪v, x⟫_ℝ : ℂ))) * q x
  set F' : ℂ → Rd d → ℂ := fun z x =>
    ((-(2 * π : ℝ) : ℂ) * Complex.I * (⟪v, x⟫_ℝ : ℂ)) * F z x
  have hcompl : ∀ᵐ x : Rd d ∂volume, x ∈ (closedBall (0 : Rd d) R)ᶜ → q x = 0 :=
    (ae_restrict_iff' isClosed_closedBall.measurableSet.compl).mp hq_supp
  intro z₀
  set M_b : ℝ := 2 * π * ‖v‖ * R
  set C_b : ℝ := Real.exp ((‖z₀‖ + 1) * M_b)
  have hF_bd : ∀ z ∈ ball z₀ 1, ∀ᵐ x : Rd d ∂volume, ‖F z x‖ ≤ C_b * ‖q x‖ := by
    intro z hz
    filter_upwards [hcompl] with x hx
    by_cases hxB : x ∈ closedBall (0 : Rd d) R
    · rw [mem_closedBall, dist_zero_right] at hxB
      dsimp only [F]
      rw [norm_mul, Complex.norm_exp]
      have hre : ((-(2 * π : ℝ) : ℂ) * Complex.I *
          ((⟪p, x⟫_ℝ : ℂ) + z * (⟪v, x⟫_ℝ : ℂ))).re = 2 * π * z.im * ⟪v, x⟫_ℝ := by
        simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
        ring
      rw [hre]
      have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
        rw [mem_ball, dist_eq_norm] at hz
        linarith [norm_sub_norm_le z z₀]
      have him_le : |z.im| ≤ ‖z₀‖ + 1 := (Complex.abs_im_le_norm z).trans hz_norm
      have hprod_le : 2 * π * z.im * ⟪v, x⟫_ℝ ≤ (‖z₀‖ + 1) * M_b := by
        calc 2 * π * z.im * ⟪v, x⟫_ℝ
            ≤ |2 * π * z.im * ⟪v, x⟫_ℝ| := le_abs_self _
          _ = 2 * π * |z.im| * |⟪v, x⟫_ℝ| := by
              rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
          _ ≤ 2 * π * (‖z₀‖ + 1) * (‖v‖ * ‖x‖) := by
              gcongr
              exact abs_real_inner_le_norm v x
          _ ≤ 2 * π * (‖z₀‖ + 1) * (‖v‖ * R) := by gcongr
          _ = (‖z₀‖ + 1) * M_b := by dsimp only [M_b]; ring
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hprod_le) (norm_nonneg _)
    · rw [show F z x = 0 by dsimp only [F]; rw [hx hxB, mul_zero], norm_zero]
      exact mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) volume := fun z => by
    have hcont : Continuous (fun x : Rd d =>
        Complex.exp ((-(2 * π : ℝ) : ℂ) * Complex.I *
          ((⟪p, x⟫_ℝ : ℂ) + z * (⟪v, x⟫_ℝ : ℂ)))) :=
      Complex.continuous_exp.comp (continuous_const.mul
        ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).add
          (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))))
    exact hcont.aestronglyMeasurable.mul hq_int.aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' z₀) volume := by
    have hcont : Continuous (fun x : Rd d =>
        ((-(2 * π : ℝ) : ℂ) * Complex.I * (⟪v, x⟫_ℝ : ℂ))) :=
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))
    exact hcont.aestronglyMeasurable.mul (hF_meas z₀)
  have hF'_bd : ∀ᵐ x : Rd d ∂volume, ∀ z ∈ ball z₀ 1, ‖F' z x‖ ≤ (M_b * C_b) * ‖q x‖ := by
    filter_upwards [hcompl] with x hx z hz
    by_cases hxB : x ∈ closedBall (0 : Rd d) R
    · rw [mem_closedBall, dist_zero_right] at hxB
      dsimp only [F', F]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
        norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 2 * π), Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp]
      have hre : ((-(2 * π : ℝ) : ℂ) * Complex.I *
          ((⟪p, x⟫_ℝ : ℂ) + z * (⟪v, x⟫_ℝ : ℂ))).re = 2 * π * z.im * ⟪v, x⟫_ℝ := by
        simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
        ring
      rw [hre]
      have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
        rw [mem_ball, dist_eq_norm] at hz
        linarith [norm_sub_norm_le z z₀]
      have him_le : |z.im| ≤ ‖z₀‖ + 1 := (Complex.abs_im_le_norm z).trans hz_norm
      have hprod_le : 2 * π * z.im * ⟪v, x⟫_ℝ ≤ (‖z₀‖ + 1) * M_b := by
        calc 2 * π * z.im * ⟪v, x⟫_ℝ
            ≤ |2 * π * z.im * ⟪v, x⟫_ℝ| := le_abs_self _
          _ = 2 * π * |z.im| * |⟪v, x⟫_ℝ| := by
              rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
          _ ≤ 2 * π * (‖z₀‖ + 1) * (‖v‖ * ‖x‖) := by
              gcongr; exact abs_real_inner_le_norm v x
          _ ≤ 2 * π * (‖z₀‖ + 1) * (‖v‖ * R) := by gcongr
          _ = (‖z₀‖ + 1) * M_b := by dsimp only [M_b]; ring
      have hinner_le : 2 * π * |⟪v, x⟫_ℝ| ≤ M_b := by
        calc 2 * π * |⟪v, x⟫_ℝ| ≤ 2 * π * (‖v‖ * ‖x‖) := by
              gcongr; exact abs_real_inner_le_norm v x
          _ ≤ 2 * π * (‖v‖ * R) := by gcongr
          _ = M_b := by dsimp only [M_b]; ring
      calc 2 * π * |⟪v, x⟫_ℝ| * (Real.exp (2 * π * z.im * ⟪v, x⟫_ℝ) * ‖q x‖)
          ≤ M_b * (C_b * ‖q x‖) := by
            gcongr
            exact Real.exp_le_exp.mpr hprod_le
        _ = (M_b * C_b) * ‖q x‖ := by ring
    · rw [show F' z x = 0 by dsimp only [F', F]; rw [hx hxB, mul_zero, mul_zero], norm_zero]
      exact mul_nonneg (mul_nonneg (by dsimp only [M_b]; positivity) (Real.exp_nonneg _))
        (norm_nonneg _)
  have hdiff :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall hF_meas)
    ((hq_int.norm.const_mul C_b).mono' (hF_meas z₀) (hF_bd z₀ (Metric.mem_ball_self zero_lt_one)))
    hF'_meas hF'_bd (hq_int.norm.const_mul (M_b * C_b))
    (Eventually.of_forall fun x z _ => by
      have hlin : HasDerivAt
          (fun w : ℂ => (-(2 * π : ℝ) : ℂ) * Complex.I *
            ((⟪p, x⟫_ℝ : ℂ) + w * (⟪v, x⟫_ℝ : ℂ)))
          ((-(2 * π : ℝ) : ℂ) * Complex.I * (⟪v, x⟫_ℝ : ℂ)) z := by
        have h1 : HasDerivAt (fun w : ℂ => (⟪p, x⟫_ℝ : ℂ) + w * (⟪v, x⟫_ℝ : ℂ))
            (⟪v, x⟫_ℝ : ℂ) z :=
          (((hasDerivAt_id z).mul_const (⟪v, x⟫_ℝ : ℂ)).const_add
            (⟪p, x⟫_ℝ : ℂ)).congr_deriv (one_mul _)
        exact h1.const_mul _
      have hexp := hlin.cexp
      exact (hexp.mul_const (q x)).congr_deriv (by dsimp only [F', F]; ring))
  exact hdiff.2.differentiableAt

/-- **Limited-Band & Limited-Aperture Born Backscattering Uniqueness (`∀ d ≥ 1`):**
Let `q ∈ L¹(ℝᵈ)` be supported in `closedBall 0 R` (`R ≥ 0`), let `(k₀, k₁)` (`0 < k₀ < k₁`) be
ANY nonempty frequency interval, and let `U ⊆ ℝᵈ` be ANY open set containing at least one unit
direction `θ₀ ∈ S^{d-1}`. If `bornBackscatter d q k θ = 0` for every `k ∈ (k₀, k₁)` and every
unit vector `θ ∈ U`, then `q =ᵐ[volume] 0`! -/
theorem bornBackscatter_limited_band_aperture_uniqueness (d : ℕ) {R k₀ k₁ : ℝ}
    (hR : 0 ≤ R) (hk₀ : 0 < k₀) (hk₀₁ : k₀ < k₁) {U : Set (Rd d)} (hU_open : IsOpen U)
    {θ₀ : Rd d} (hθ₀_mem : θ₀ ∈ U) (hθ₀_unit : ‖θ₀‖ = 1) {q : Rd d → ℂ}
    (hq_int : Integrable q volume)
    (hq_supp : q =ᵐ[volume.restrict (closedBall (0 : Rd d) R)ᶜ] 0)
    (hzero : ∀ (k : ℝ) (θ : Rd d), k ∈ Ioo k₀ k₁ → θ ∈ U → ‖θ‖ = 1 →
      bornBackscatter d q k θ = 0) :
    q =ᵐ[volume] 0 := by
  -- Step 1: Exhibit a nonempty open ball `ball ξ₀ δ` where `𝓕 q` vanishes identically!
  set k_m : ℝ := (k₀ + k₁) / 2
  have hk_m_pos : 0 < k_m := by dsimp only [k_m]; linarith
  set ξ₀ : Rd d := -(k_m / π) • θ₀
  have hξ₀_norm : ‖ξ₀‖ = k_m / π := by
    dsimp only [ξ₀]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hk_m_pos Real.pi_pos),
      hθ₀_unit, mul_one]
  obtain ⟨ε_U, hε_U, hball_U⟩ := Metric.isOpen_iff.mp hU_open θ₀ hθ₀_mem
  set δ_k : ℝ := (k₁ - k₀) / (4 * π)
  set δ : ℝ := min δ_k (min (k_m / (2 * π)) (k_m * ε_U / (8 * π)))
  have hδ : 0 < δ := by
    dsimp only [δ, δ_k]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hF_ball : ∀ ξ ∈ ball ξ₀ δ, 𝓕 q ξ = 0 := by
    intro ξ hξ
    rw [mem_ball, dist_eq_norm] at hξ
    have hξ_ne : ξ ≠ 0 := by
      intro h0; rw [h0, zero_sub, norm_neg, hξ₀_norm] at hξ
      have hle : δ ≤ k_m / (2 * π) := (min_le_right _ _).trans (min_le_left _ _)
      have hhalf : k_m / (2 * π) = (k_m / π) / 2 := by ring
      linarith [div_pos hk_m_pos Real.pi_pos]
    have hnorm_diff : |‖ξ‖ - k_m / π| < δ := by
      rw [← hξ₀_norm]
      exact (abs_norm_sub_norm_le ξ ξ₀).trans_lt hξ
    have hδ_le_dk : δ ≤ δ_k := min_le_left _ _
    have hk_in : π * ‖ξ‖ ∈ Ioo k₀ k₁ := by
      have h1 := (abs_lt.mp hnorm_diff).1
      have h2 := (abs_lt.mp hnorm_diff).2
      have hpi_pos := Real.pi_pos
      constructor
      · have hmul : π * (-δ_k) < π * (‖ξ‖ - k_m / π) :=
          mul_lt_mul_of_pos_left (by linarith) hpi_pos
        have hcalc : π * (‖ξ‖ - k_m / π) = π * ‖ξ‖ - k_m := by field_simp [Real.pi_ne_zero]
        have hcalc2 : π * (-δ_k) = -(k₁ - k₀) / 4 := by
          dsimp only [δ_k]; field_simp [Real.pi_ne_zero]
        rw [hcalc, hcalc2] at hmul; dsimp only [k_m] at hmul; linarith
      · have hmul : π * (‖ξ‖ - k_m / π) < π * δ_k :=
          mul_lt_mul_of_pos_left (by linarith) hpi_pos
        have hcalc : π * (‖ξ‖ - k_m / π) = π * ‖ξ‖ - k_m := by field_simp [Real.pi_ne_zero]
        have hcalc2 : π * δ_k = (k₁ - k₀) / 4 := by
          dsimp only [δ_k]; field_simp [Real.pi_ne_zero]
        rw [hcalc, hcalc2] at hmul; dsimp only [k_m] at hmul; linarith
    have hξ_lb : k_m / (2 * π) ≤ ‖ξ‖ := by
      have hle : δ ≤ k_m / (2 * π) := (min_le_right _ _).trans (min_le_left _ _)
      have h1 := (abs_lt.mp hnorm_diff).1
      linarith [show k_m / π - k_m / (2 * π) = k_m / (2 * π) by ring]
    set θ : Rd d := -(‖ξ‖⁻¹ • ξ)
    have hθ_unit : ‖θ‖ = 1 := by
      dsimp only [θ]
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ_ne)]
    have hθ_in_U : θ ∈ U := by
      apply hball_U
      rw [mem_ball, dist_eq_norm]
      have hdecomp : θ - θ₀ = -(‖ξ‖⁻¹ • (ξ - ξ₀)) - (‖ξ‖⁻¹ * (‖ξ‖ - k_m / π)) • θ₀ := by
        dsimp only [θ, ξ₀]
        have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ_ne
        rw [smul_sub, neg_sub, smul_smul, mul_neg, neg_smul, mul_sub, sub_smul,
          inv_mul_cancel₀ hn, one_smul]
        abel
      have hdist_le : ‖θ - θ₀‖ ≤ 2 * δ / ‖ξ‖ := by
        rw [hdecomp]
        calc ‖-(‖ξ‖⁻¹ • (ξ - ξ₀)) - (‖ξ‖⁻¹ * (‖ξ‖ - k_m / π)) • θ₀‖
            ≤ ‖-(‖ξ‖⁻¹ • (ξ - ξ₀))‖ + ‖(‖ξ‖⁻¹ * (‖ξ‖ - k_m / π)) • θ₀‖ := norm_sub_le _ _
          _ = ‖ξ‖⁻¹ * ‖ξ - ξ₀‖ + ‖ξ‖⁻¹ * |‖ξ‖ - k_m / π| := by
              rw [norm_neg, norm_smul, norm_smul, hθ₀_unit, mul_one, Real.norm_eq_abs,
                Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
                abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
          _ ≤ ‖ξ‖⁻¹ * δ + ‖ξ‖⁻¹ * δ :=
              add_le_add (mul_le_mul_of_nonneg_left hξ.le (inv_nonneg.mpr (norm_nonneg _)))
                (mul_le_mul_of_nonneg_left hnorm_diff.le (inv_nonneg.mpr (norm_nonneg _)))
          _ = 2 * δ / ‖ξ‖ := by ring
      have hδ_le_eps : δ ≤ k_m * ε_U / (8 * π) := (min_le_right _ _).trans (min_le_right _ _)
      calc ‖θ - θ₀‖ ≤ 2 * δ / ‖ξ‖ := hdist_le
        _ ≤ 2 * (k_m * ε_U / (8 * π)) / (k_m / (2 * π)) := by
            have h1 : 2 * δ ≤ 2 * (k_m * ε_U / (8 * π)) := by linarith
            exact div_le_div₀ (by positivity) h1 (by positivity) hξ_lb
        _ = ε_U / 2 := by field_simp [Real.pi_ne_zero, hk_m_pos.ne']; ring
        _ < ε_U := by linarith
    rw [fourier_eq_neg_bornBackscatter d q hξ_ne, hzero (π * ‖ξ‖) θ hk_in hθ_in_U hθ_unit, neg_zero]
  -- Step 2: Propagate `𝓕 q = 0` from `ball ξ₀ δ` to all `ξ ∈ ℝᵈ` via 1D entire slices!
  have hF_all : ∀ ξ : Rd d, 𝓕 q ξ = 0 := by
    intro ξ
    set v : Rd d := ξ - ξ₀
    let G : ℂ → ℂ := fun z =>
      ∫ x : Rd d, Complex.exp ((-(2 * π : ℝ) : ℂ) * Complex.I *
        ((⟪ξ₀, x⟫_ℝ : ℂ) + z * (⟪v, x⟫_ℝ : ℂ))) * q x
    have hG_an : AnalyticOnNhd ℂ G univ :=
      (entire_fourier_line hR hq_int hq_supp ξ₀ v).differentiableOn.analyticOnNhd isOpen_univ
    have hG_real : ∀ t : ℝ, G (t : ℂ) = 𝓕 q (ξ₀ + t • v) := fun t => by
      dsimp only [G]
      rw [Real.fourier_eq']
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [smul_eq_mul]
      congr 2
      rw [inner_add_right x ξ₀ (t • v), inner_smul_right x v t, real_inner_comm x ξ₀,
        real_inner_comm x v]
      push_cast; ring
    have hG_zero_small : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), G z = 0 := by
      have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), G z = 0 := by
        rw [frequently_nhdsWithin_iff, Filter.Frequently]
        intro hne
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hne
        set t : ℝ := min (ε / 2) (δ / (2 * (‖v‖ + 1)))
        have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
        have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) ε := by
          rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
          exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hnot := hball ht_ball
        refine hnot ⟨?_, Complex.ofReal_ne_zero.mpr ht_pos.ne'⟩
        rw [hG_real t]
        apply hF_ball
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht_pos]
        calc t * ‖v‖ ≤ (δ / (2 * (‖v‖ + 1))) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
          _ = (δ / 2) * (‖v‖ / (‖v‖ + 1)) := by
              have hne_v : (‖v‖ + 1 : ℝ) ≠ 0 := by positivity
              field_simp [hne_v]
          _ < (δ / 2) * 1 := mul_lt_mul_of_pos_left
              ((div_lt_one (by positivity)).mpr (by linarith)) (by positivity)
          _ < δ := by linarith
      exact (hG_an 0 (mem_univ 0)).eventually_eq_zero_or_eventually_ne_zero.resolve_right
        (fun hne => hfreq hne)
    have hG_all0 : EqOn G 0 univ :=
      hG_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 0)
        hG_zero_small
    have h1 := hG_all0 (mem_univ (1 : ℂ))
    have h1r : G ((1 : ℝ) : ℂ) = 0 := by simpa using h1
    rw [hG_real 1, one_smul] at h1r
    simpa [v] using h1r
  -- Step 3: Deduce `q =ᵐ 0` from `∀ ξ, 𝓕 q ξ = 0` by testing against `C_c^∞(ℝᵈ, ℝ)`!
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hq_int.locallyIntegrable
    fun g hg_smooth hg_supp => ?_
  let ψ : 𝓢(Rd d, ℂ) :=
    (hg_supp.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hg_smooth)
  have hψ_val : ∀ x : Rd d, (g x : ℂ) = 𝓕 ((𝓕⁻ ψ : 𝓢(Rd d, ℂ)) : Rd d → ℂ) x := fun x => by
    have h1 : 𝓕 (𝓕⁻ ψ) = ψ := FourierTransform.fourier_fourierInv_eq ψ
    have h2 := congrArg (fun f : 𝓢(Rd d, ℂ) => f x) h1
    rw [SchwartzMap.fourier_coe] at h2
    exact h2.symm
  have hself := integral_smul_fourier_eq hq_int (𝓕⁻ ψ)
  have hzero_rhs : ∫ ξ : Rd d, (𝓕⁻ ψ : 𝓢(Rd d, ℂ)) ξ • 𝓕 q ξ = 0 := by
    simp [hF_all]
  rw [hzero_rhs] at hself
  rw [hself]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Complex.real_smul, hψ_val x, smul_eq_mul]

end BornBackscattering

/-! ## Section 2: 3D Axis-Aligned Spherical Coordinates & Single-Direction Radial Born Inversion -/

section RadialAndSpherical3D

/-- Standard third coordinate basis vector `e₃ = (0, 0, 1)` in `ℝ³`. -/
def e3R3 : R3 := EuclideanSpace.single (2 : Fin 3) 1

lemma norm_e3R3 : ‖e3R3‖ = 1 := by
  unfold e3R3
  rw [EuclideanSpace.norm_eq]
  simp [EuclideanSpace.single]

/-- Explicit linear isometry `Q : R3 ≃ₗᵢ[ℝ] R3` mapping `e₃ ↦ θ` for any unit vector `θ ∈ S²`
(identity if `θ = e₃`, Householder reflection across `(e₃ - θ)⊥` otherwise). -/
def orthoMapFromE3 (θ : R3) (_hθ : ‖θ‖ = 1) : R3 ≃ₗᵢ[ℝ] R3 :=
  if h : θ = e3R3 then
    LinearIsometryEquiv.refl ℝ R3
  else
    let w : R3 := e3R3 - θ
    have hw : w ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hwn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    let f : R3 →ₗ[ℝ] R3 :=
      { toFun := fun v => v - ((2 / ‖w‖ ^ 2) * ⟪v, w⟫_ℝ) • w
        map_add' := fun u v => by
          rw [inner_add_left, mul_add, add_smul]; abel
        map_smul' := fun c v => by
          rw [inner_smul_left, RCLike.conj_to_real, RingHom.id_apply, smul_sub c v, smul_smul]
          congr 2; ring }
    have hinv : ∀ v : R3, f (f v) = v := fun v => by
      dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
      have hinner : ⟪v - ((2 / ‖w‖ ^ 2) * ⟪v, w⟫_ℝ) • w, w⟫_ℝ = -⟪v, w⟫_ℝ := by
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        field_simp [hwn]; ring
      rw [hinner]
      have hneg : (2 / ‖w‖ ^ 2 * -⟪v, w⟫_ℝ) • w = -((2 / ‖w‖ ^ 2 * ⟪v, w⟫_ℝ) • w) := by
        rw [← neg_smul]; congr 1; ring
      rw [hneg, sub_neg_eq_add, sub_add_cancel]
    have hnorm : ∀ v : R3, ‖f v‖ = ‖v‖ := fun v => by
      dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖v - ((2 / ‖w‖ ^ 2) * ⟪v, w⟫_ℝ) • w‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        field_simp [hwn]; ring
      nlinarith [norm_nonneg (v - ((2 / ‖w‖ ^ 2) * ⟪v, w⟫_ℝ) • w), norm_nonneg v]
    { toLinearEquiv := LinearEquiv.ofLinearMap f f (LinearMap.ext hinv) (LinearMap.ext hinv)
      norm_map' := hnorm }

theorem orthoMapFromE3_apply_e3 (θ : R3) (hθ : ‖θ‖ = 1) :
    orthoMapFromE3 θ hθ e3R3 = θ := by
  unfold orthoMapFromE3
  split_ifs with h
  · exact h.symm
  · set w : R3 := e3R3 - θ
    change e3R3 - (2 / ‖w‖ ^ 2 * ⟪e3R3, w⟫_ℝ) • w = θ
    have hw : w ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hwn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    have hsq : ‖w‖ ^ 2 = 2 * (1 - ⟪e3R3, θ⟫_ℝ) := by
      dsimp only [w]
      rw [norm_sub_sq_real, norm_e3R3, hθ]
      ring
    have hin : ⟪e3R3, w⟫_ℝ = 1 - ⟪e3R3, θ⟫_ℝ := by
      dsimp only [w]
      rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_e3R3]; ring
    have hcoef : 2 / ‖w‖ ^ 2 * ⟪e3R3, w⟫_ℝ = 1 := by
      rw [hsq] at hwn
      have h1 : 1 - ⟪e3R3, θ⟫_ℝ ≠ 0 := fun h0 => hwn (by rw [h0, mul_zero])
      rw [hin, hsq]
      field_simp [h1]
    rw [hcoef, one_smul]
    dsimp only [w]
    abel

/-- Volume-preserving measurable equivalence `ℝ × ℝ × ℝ ≃ᵐ R3` sending `(a, b, c) ↦ (a, b, c)`. -/
def tripleToR3Equiv : (ℝ × ℝ × ℝ) ≃ᵐ R3 :=
  ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow.symm).trans
    (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm).trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))

lemma tripleToR3Equiv_apply (a b c : ℝ) :
    tripleToR3Equiv (a, b, c) = WithLp.toLp 2 ![a, b, c] := by
  ext i
  fin_cases i <;> rfl

lemma tripleToR3Equiv_measurePreserving :
    MeasurePreserving tripleToR3Equiv (volume : Measure (ℝ × ℝ × ℝ)) (volume : Measure R3) := by
  have h1 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow.symm)
      (volume : Measure (ℝ × ℝ × ℝ)) (volume : Measure (ℝ × (Fin 2 → ℝ))) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod
      ((volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow)
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
      (volume : Measure (ℝ × (Fin 2 → ℝ))) (volume : Measure (Fin 3 → ℝ)) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
  have h3 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
      (volume : Measure (Fin 3 → ℝ)) (volume : Measure R3) :=
    PiLp.volume_preserving_toLp (Fin 3)
  exact h3.comp (h2.comp h1)

/-- Spherical-coordinate point in `R3` relative to the orthonormal frame `orthoMapFromE3 θ hθ`
with polar axis `θ`: radius `r`, azimuth `φ`, polar angle `u` from `θ`. -/
def sphericalPoint (θ : R3) (hθ : ‖θ‖ = 1) (r φ u : ℝ) : R3 :=
  orthoMapFromE3 θ hθ
    (WithLp.toLp 2 ![r * Real.sin u * Real.cos φ, r * Real.sin u * Real.sin φ, r * Real.cos u])

lemma norm_sphericalPoint (θ : R3) (hθ : ‖θ‖ = 1) {r : ℝ} (hr : 0 ≤ r) (φ u : ℝ) :
    ‖sphericalPoint θ hθ r φ u‖ = r := by
  unfold sphericalPoint
  rw [(orthoMapFromE3 θ hθ).norm_map]
  have hsq : ‖(WithLp.toLp 2
      ![r * Real.sin u * Real.cos φ, r * Real.sin u * Real.sin φ, r * Real.cos u] : R3)‖ ^ 2 =
      r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change (r * Real.sin u * Real.cos φ) ^ 2 + (r * Real.sin u * Real.sin φ) ^ 2 +
        (r * Real.cos u) ^ 2 = r ^ 2
    calc (r * Real.sin u * Real.cos φ) ^ 2 + (r * Real.sin u * Real.sin φ) ^ 2 +
          (r * Real.cos u) ^ 2
        = r ^ 2 * Real.sin u ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) +
            r ^ 2 * Real.cos u ^ 2 := by ring
      _ = r ^ 2 * (Real.sin u ^ 2 + Real.cos u ^ 2) := by
          rw [Real.sin_sq_add_cos_sq φ, mul_one]; ring
      _ = r ^ 2 := by rw [Real.sin_sq_add_cos_sq u, mul_one]
  nlinarith [norm_nonneg (WithLp.toLp 2
    ![r * Real.sin u * Real.cos φ, r * Real.sin u * Real.sin φ, r * Real.cos u] : R3)]

lemma inner_sphericalPoint_axis (θ : R3) (hθ : ‖θ‖ = 1) (r φ u : ℝ) :
    ⟪sphericalPoint θ hθ r φ u, θ⟫_ℝ = r * Real.cos u := by
  have heq : ⟪sphericalPoint θ hθ r φ u, θ⟫_ℝ =
      ⟪sphericalPoint θ hθ r φ u, orthoMapFromE3 θ hθ e3R3⟫_ℝ := by
    rw [orthoMapFromE3_apply_e3 θ hθ]
  rw [heq]
  unfold sphericalPoint
  rw [(orthoMapFromE3 θ hθ).inner_map_map]
  unfold e3R3
  rw [EuclideanSpace.inner_single_right]
  simp

/-- **3D Axis-Aligned Spherical-Coordinate Integration Formula:**
for ANY unit vector `θ ∈ S²` and ANY function `f : R3 → E` (`CompleteSpace E`),
$$\int_{\mathbb{R}^3} f(x)\,dx = \int_{r>0,\,0<\phi<2\pi,\,0<u<\pi}
  r^2 \sin u \cdot f(\mathrm{sphericalPoint}\,\theta\,r\,\phi\,u)\,dr\,d\phi\,du.$$ -/
theorem integral_R3_spherical_axis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (θ : R3) (hθ : ‖θ‖ = 1) (f : R3 → E) :
    ∫ x : R3, f x =
      ∫ p in {p : ℝ × ℝ × ℝ |
          0 < p.1 ∧ 0 < p.2.1 ∧ p.2.1 < 2 * π ∧ 0 < p.2.2 ∧ p.2.2 < π},
        (p.1 ^ 2 * Real.sin p.2.2 : ℝ) •
          f (sphericalPoint θ hθ p.1 p.2.1 p.2.2) := by
  have hQ : ∫ x : R3, f x = ∫ y : R3, f (orthoMapFromE3 θ hθ y) :=
    ((orthoMapFromE3 θ hθ).measurePreserving.integral_comp
      (orthoMapFromE3 θ hθ).toHomeomorph.measurableEmbedding f).symm
  have hT : ∫ y : R3, f (orthoMapFromE3 θ hθ y) =
      ∫ p : ℝ × ℝ × ℝ, f (orthoMapFromE3 θ hθ (tripleToR3Equiv p)) :=
    (tripleToR3Equiv_measurePreserving.integral_comp
      tripleToR3Equiv.measurableEmbedding (fun y => f (orthoMapFromE3 θ hθ y))).symm
  rw [hQ, hT, ← integral_comp_spherical_symm (fun p => f (orthoMapFromE3 θ hθ (tripleToR3Equiv p)))]
  refine setIntegral_congr_fun ?_ fun p _ => ?_
  · have heq : {p : ℝ × ℝ × ℝ |
        0 < p.1 ∧ 0 < p.2.1 ∧ p.2.1 < 2 * π ∧ 0 < p.2.2 ∧ p.2.2 < π} =
        Ioi (0 : ℝ) ×ˢ (Ioo 0 (2 * π) ×ˢ Ioo 0 π) := by
      ext p; simp [and_assoc]
    rw [heq]
    exact measurableSet_Ioi.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  · rw [tripleToR3Equiv_apply]; rfl

/-- Exact 1D polar-angle oscillatory integral: for `a ≠ 0`,
`∫ u in (0 : ℝ)..π, sin u * exp(i a cos u) du = (2 / a) * sin a`. -/
lemma integral_sin_mul_cexp_cos {a : ℝ} (ha : a ≠ 0) :
    ∫ u in (0 : ℝ)..π, (Real.sin u : ℂ) * Complex.exp (Complex.I * ((a * Real.cos u : ℝ) : ℂ)) =
      (((2 * Real.sin a / a : ℝ) : ℂ)) := by
  let F : ℝ → ℂ := fun u =>
    (-(Complex.I * (a : ℂ)))⁻¹ * Complex.exp (Complex.I * ((a * Real.cos u : ℝ) : ℂ))
  have hF_deriv : ∀ u ∈ [[(0 : ℝ), π]],
      HasDerivAt F
        ((Real.sin u : ℂ) * Complex.exp (Complex.I * ((a * Real.cos u : ℝ) : ℂ))) u := by
    intro u _
    have hcos : HasDerivAt (fun t : ℝ => ((a * Real.cos t : ℝ) : ℂ))
        ((-(a * Real.sin u) : ℝ) : ℂ) u := by
      have h1 : HasDerivAt (fun t : ℝ => a * Real.cos t) (-(a * Real.sin u)) u := by
        convert (Real.hasDerivAt_cos u).const_mul a using 1; ring
      exact h1.ofReal_comp
    have harg : HasDerivAt (fun t : ℝ => Complex.I * ((a * Real.cos t : ℝ) : ℂ))
        (Complex.I * ((-(a * Real.sin u) : ℝ) : ℂ)) u := hcos.const_mul Complex.I
    have hmul := harg.cexp.const_mul (-(Complex.I * (a : ℂ)))⁻¹
    refine hmul.congr_deriv ?_
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    push_cast
    field_simp [haC, Complex.I_ne_zero]
  have hint : IntervalIntegrable
      (fun u : ℝ => (Real.sin u : ℂ) * Complex.exp (Complex.I * ((a * Real.cos u : ℝ) : ℂ)))
      volume 0 π := by
    refine Continuous.intervalIntegrable ?_ 0 π
    exact (Complex.continuous_ofReal.comp Real.continuous_sin).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul Real.continuous_cos))))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
  dsimp only [F]
  rw [Real.cos_pi, Real.cos_zero, mul_neg_one, mul_one]
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hsin : (Real.sin a : ℂ) =
      (Complex.exp ((a : ℂ) * Complex.I) - Complex.exp (-((a : ℂ) * Complex.I))) /
        (2 * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin]
    field_simp [Complex.I_ne_zero]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, hsin]
  have he1 : Complex.I * ((-a : ℝ) : ℂ) = -((a : ℂ) * Complex.I) := by push_cast; ring
  have he2 : Complex.I * (a : ℂ) = (a : ℂ) * Complex.I := by ring
  rw [he1, he2]
  field_simp [haC, Complex.I_ne_zero]
  ring

/-- **Exact 3D Radial Born Backscattering Sine-Transform Identity:**
for any radial potential `q(x) = q₀(‖x‖)` vanishing outside `closedBall 0 R` (`R > 0`) with
radial profile `q₀` satisfying `AEStronglyMeasurable q₀ (volume.restrict (Ioc 0 R))` and
`IntegrableOn (fun r => r ^ 2 * ‖q₀ r‖) (Ioc 0 R) volume`, ANY unit direction `θ ∈ S²`, and
ANY `k ≠ 0`,
$$B_q^{\mathrm{Born}}(k, \theta) = -\frac{2\pi}{k} \int_0^R r\,q_0(r)\,\sin(2 k r)\,dr.$$ -/
theorem radial_bornBackscatter_eq_sine_transform {R : ℝ} (hR : 0 < R)
    {q : R3 → ℂ} {q₀ : ℝ → ℂ} (hq_rad : ∀ x : R3, q x = q₀ ‖x‖)
    (hq_supp : ∀ r : ℝ, R < r → q₀ r = 0)
    (hq₀_meas : AEStronglyMeasurable q₀ (volume.restrict (Ioc 0 R)))
    (hq₀_int : IntegrableOn (fun r : ℝ => r ^ 2 * ‖q₀ r‖) (Ioc 0 R) volume)
    {θ : R3} (hθ : ‖θ‖ = 1) {k : ℝ} (hk : k ≠ 0) :
    bornBackscatter 3 q k θ =
      (-((2 * π / k : ℝ) : ℂ)) *
        ∫ r in (0 : ℝ)..R, (r : ℂ) * q₀ r * (Real.sin (2 * k * r) : ℂ) := by
  set S : Set (ℝ × ℝ × ℝ) :=
    {p | 0 < p.1 ∧ 0 < p.2.1 ∧ p.2.1 < 2 * π ∧ 0 < p.2.2 ∧ p.2.2 < π}
  have hS_eq : S = Ioi (0 : ℝ) ×ˢ (Ioo 0 (2 * π) ×ˢ Ioo 0 π) := by
    ext p; simp [S, and_assoc]
  set S_R : Set (ℝ × ℝ × ℝ) := Ioc (0 : ℝ) R ×ˢ (Ioo 0 (2 * π) ×ˢ Ioo 0 π)
  set F : R3 → ℂ := fun x => Complex.exp (Complex.I * ((2 * k * ⟪x, θ⟫_ℝ : ℝ) : ℂ)) * q x
  unfold bornBackscatter
  rw [integral_R3_spherical_axis θ hθ F]
  have hS_to_SR :
      ∫ p in S, (p.1 ^ 2 * Real.sin p.2.2 : ℝ) • F (sphericalPoint θ hθ p.1 p.2.1 p.2.2) =
      ∫ p in S_R, (p.1 ^ 2 * Real.sin p.2.2 : ℝ) • F (sphericalPoint θ hθ p.1 p.2.1 p.2.2) := by
    have hsub : S_R ⊆ S := by
      rw [hS_eq]
      exact Set.prod_mono Ioc_subset_Ioi_self Subset.rfl
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero ?_ hsub ?_
    · rw [hS_eq]
      exact (measurableSet_Ioi.prod (measurableSet_Ioo.prod measurableSet_Ioo)).nullMeasurableSet
    · filter_upwards with p hp
      have hpS := hp.1
      have hpR := hp.2
      have hr_gt : R < p.1 := by
        by_contra hle; push Not at hle
        exact hpR ⟨⟨hpS.1, hle⟩, ⟨hpS.2.1, hpS.2.2.1⟩, ⟨hpS.2.2.2.1, hpS.2.2.2.2⟩⟩
      dsimp only [F]
      rw [hq_rad, norm_sphericalPoint θ hθ hpS.1.le, hq_supp p.1 hr_gt, mul_zero, smul_zero]
  rw [hS_to_SR]
  have hSR_eval :
      ∫ p in S_R, (p.1 ^ 2 * Real.sin p.2.2 : ℝ) • F (sphericalPoint θ hθ p.1 p.2.1 p.2.2) =
      ∫ p in S_R, ((p.1 ^ 2 : ℝ) : ℂ) * q₀ p.1 *
        ((Real.sin p.2.2 : ℂ) *
          Complex.exp (Complex.I * ((2 * k * p.1 * Real.cos p.2.2 : ℝ) : ℂ))) := by
    refine setIntegral_congr_fun
      (measurableSet_Ioc.prod (measurableSet_Ioo.prod measurableSet_Ioo)) fun p hp => ?_
    dsimp only [F]
    rw [hq_rad, norm_sphericalPoint θ hθ hp.1.1.le, inner_sphericalPoint_axis θ hθ,
      Complex.real_smul,
      show (2 * k * (p.1 * Real.cos p.2.2) : ℝ) = 2 * k * p.1 * Real.cos p.2.2 by ring]
    push_cast; ring
  rw [hSR_eval]
  -- Apply Fubini (`setIntegral_prod`) on `Ioc 0 R ×ˢ (Ioo 0 (2π) ×ˢ Ioo 0 π)`!
  have hint_prod : IntegrableOn
      (fun p : ℝ × ℝ × ℝ => ((p.1 ^ 2 : ℝ) : ℂ) * q₀ p.1 *
        ((Real.sin p.2.2 : ℂ) *
          Complex.exp (Complex.I * ((2 * k * p.1 * Real.cos p.2.2 : ℝ) : ℂ)))) S_R
      (volume.prod volume) := by
    have hdom_r : IntegrableOn (fun r : ℝ => r ^ 2 * ‖q₀ r‖) (Ioc 0 R) volume := hq₀_int
    have hdom_ang : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) (Ioo 0 (2 * π) ×ˢ Ioo 0 π) volume := by
      have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (2 * π))) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) π)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact integrable_const (1 : ℝ)
    have hdom : IntegrableOn (fun p : ℝ × ℝ × ℝ => (p.1 ^ 2 * ‖q₀ p.1‖) * (1 : ℝ)) S_R
        (volume.prod volume) := by
      rw [IntegrableOn, show S_R = Ioc 0 R ×ˢ (Ioo 0 (2 * π) ×ˢ Ioo 0 π) from rfl,
        ← Measure.prod_restrict]
      exact hdom_r.mul_prod hdom_ang
    refine hdom.mono' ?_ ?_
    · rw [show S_R = Ioc 0 R ×ˢ (Ioo 0 (2 * π) ×ˢ Ioo 0 π) from rfl, ← Measure.prod_restrict]
      have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ × ℝ => ((p.1 ^ 2 : ℝ) : ℂ) * q₀ p.1)
          ((volume.restrict (Ioc 0 R)).prod
            (volume.restrict (Ioo 0 (2 * π) ×ˢ Ioo 0 π))) :=
        ((Complex.continuous_ofReal.comp (continuous_pow 2)).aestronglyMeasurable.mul
          hq₀_meas).comp_fst
      have hm2 : Continuous (fun p : ℝ × ℝ × ℝ =>
          (Real.sin p.2.2 : ℂ) *
            Complex.exp (Complex.I * ((2 * k * p.1 * Real.cos p.2.2 : ℝ) : ℂ))) :=
        (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd.snd)).mul
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp
              ((continuous_const.mul continuous_fst).mul
                (Real.continuous_cos.comp continuous_snd.snd)))))
      exact hm1.mul hm2.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem
        (measurableSet_Ioc.prod (measurableSet_Ioo.prod measurableSet_Ioo))] with p _
      rw [mul_one, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg p.1), Complex.norm_real, Real.norm_eq_abs]
      have hexp : ‖Complex.exp (Complex.I * ((2 * k * p.1 * Real.cos p.2.2 : ℝ) : ℂ))‖ = 1 := by
        have ha : Complex.I * ((2 * k * p.1 * Real.cos p.2.2 : ℝ) : ℂ) =
            ((2 * k * p.1 * Real.cos p.2.2 : ℝ) : ℂ) * Complex.I := by ring
        rw [ha, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, mul_one]
      have hsin_le : |Real.sin p.2.2| ≤ 1 := Real.abs_sin_le_one p.2.2
      calc p.1 ^ 2 * ‖q₀ p.1‖ * |Real.sin p.2.2|
          ≤ p.1 ^ 2 * ‖q₀ p.1‖ * 1 :=
            mul_le_mul_of_nonneg_left hsin_le (mul_nonneg (sq_nonneg _) (norm_nonneg _))
        _ = p.1 ^ 2 * ‖q₀ p.1‖ := mul_one _
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint_prod]
  have hinner : ∀ r ∈ Ioc (0 : ℝ) R,
      ∫ a in Ioo (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) π,
        ((r ^ 2 : ℝ) : ℂ) * q₀ r *
          ((Real.sin a.2 : ℂ) * Complex.exp (Complex.I * ((2 * k * r * Real.cos a.2 : ℝ) : ℂ))) =
      ((2 * π / k : ℝ) : ℂ) * ((r : ℂ) * q₀ r * (Real.sin (2 * k * r) : ℂ)) := by
    intro r hr
    rw [integral_const_mul]
    have hprod_ang :
        ∫ a in Ioo (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) π,
          (Real.sin a.2 : ℂ) * Complex.exp (Complex.I * ((2 * k * r * Real.cos a.2 : ℝ) : ℂ)) =
        (∫ _ in Ioo (0 : ℝ) (2 * π), (1 : ℂ)) *
        (∫ u in Ioo (0 : ℝ) π,
          (Real.sin u : ℂ) * Complex.exp (Complex.I * ((2 * k * r * Real.cos u : ℝ) : ℂ))) := by
      have h1 := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (s := Ioo (0 : ℝ) (2 * π)) (t := Ioo (0 : ℝ) π)
        (fun _ : ℝ => (1 : ℂ))
        (fun u : ℝ =>
          (Real.sin u : ℂ) * Complex.exp (Complex.I * ((2 * k * r * Real.cos u : ℝ) : ℂ)))
      rw [Measure.volume_eq_prod]
      simpa only [one_mul] using h1
    rw [hprod_ang]
    have hphi : ∫ _ in Ioo (0 : ℝ) (2 * π), (1 : ℂ) = ((2 * π : ℝ) : ℂ) := by
      rw [setIntegral_const, Complex.real_smul, mul_one, Measure.real_def, Real.volume_Ioo,
        sub_zero, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * π)]
    have hu_eq : ∫ u in Ioo (0 : ℝ) π,
          (Real.sin u : ℂ) * Complex.exp (Complex.I * ((2 * k * r * Real.cos u : ℝ) : ℂ)) =
        ∫ u in (0 : ℝ)..π,
          (Real.sin u : ℂ) * Complex.exp (Complex.I * ((2 * k * r * Real.cos u : ℝ) : ℂ)) := by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_Ioc_eq_integral_Ioo]
    rw [hphi, hu_eq, integral_sin_mul_cexp_cos (mul_ne_zero (mul_ne_zero two_ne_zero hk) hr.1.ne')]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    push_cast
    field_simp [hrC, hkC]
  rw [setIntegral_congr_fun measurableSet_Ioc hinner, integral_const_mul,
    ← intervalIntegral.integral_of_le hR.le]
  ring

/-- For a radial function `q(x) = q₀(‖x‖)` on `ℝ³`, its Fourier transform is radial and depends
only on `‖ξ‖`, matching `-bornBackscatter 3 q (π ‖ξ‖) θ₀` for ANY fixed unit vector `θ₀ ∈ S²`. -/
lemma fourier_radial_eq_neg_bornBackscatter {q : R3 → ℂ} {q₀ : ℝ → ℂ}
    (hq_rad : ∀ x : R3, q x = q₀ ‖x‖) {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1) (ξ : R3) :
    𝓕 q ξ = -bornBackscatter 3 q (π * ‖ξ‖) θ₀ := by
  rw [bornBackscatter_eq_neg_fourier, neg_neg]
  have hpi : (π * ‖ξ‖ / π) = ‖ξ‖ := by field_simp [Real.pi_ne_zero]
  rw [hpi]
  by_cases hξ : ξ = 0
  · simp [hξ]
  · set u_ξ : R3 := ‖ξ‖⁻¹ • ξ
    have hu_unit : ‖u_ξ‖ = 1 := by
      dsimp only [u_ξ]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
    have hneg_unit : ‖-θ₀‖ = 1 := by rw [norm_neg, hθ₀]
    let Q : R3 ≃ₗᵢ[ℝ] R3 := (orthoMapFromE3 (-θ₀) hneg_unit).symm.trans (orthoMapFromE3 u_ξ hu_unit)
    have hQ_map : Q (-θ₀) = u_ξ := by
      dsimp only [Q]
      rw [LinearIsometryEquiv.trans_apply]
      have h1 : (orthoMapFromE3 (-θ₀) hneg_unit).symm (-θ₀) = e3R3 := by
        apply (orthoMapFromE3 (-θ₀) hneg_unit).injective
        rw [LinearIsometryEquiv.apply_symm_apply, orthoMapFromE3_apply_e3]
      rw [h1, orthoMapFromE3_apply_e3]
    have hQ_ξ : Q (-(‖ξ‖ • θ₀)) = ξ := by
      rw [← smul_neg, map_smul, hQ_map]
      dsimp only [u_ξ]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hξ), one_smul]
    have hq_comp : q ∘ Q = q := by
      funext x; dsimp only [Function.comp_apply]; rw [hq_rad, hq_rad, Q.norm_map]
    have hF := Real.fourier_comp_linearIsometry Q q (-(‖ξ‖ • θ₀))
    rw [hq_comp, hQ_ξ] at hF
    rw [neg_smul, hF.symm]

/-- Single-direction closed-form radial Born backscattering reconstruction operator from
monostatic data `B_rad(k) = B_q(k, θ₀)` along ONE single fixed unit direction `θ₀ ∈ S²`. -/
def radialBornBackscatterRecon (B_rad : ℝ → ℂ) (x : R3) : ℂ :=
  𝓕⁻ (fun ξ : R3 => -B_rad (π * ‖ξ‖)) x

/-- **Single-Direction Radial Born Backscattering Closed-Form Inversion (3D):**
for ANY continuous radial potential `q(x) = q₀(‖x‖)` with `q, 𝓕 q ∈ L¹(ℝ³)` and ANY SINGLE
fixed unit look direction `θ₀ ∈ S²`, `radialBornBackscatterRecon` recovers `q(x)` identically
at every `x ∈ ℝ³`! -/
theorem radial_bornBackscatter_exact_inversion_single_dir {q : R3 → ℂ} {q₀ : ℝ → ℂ}
    (hq_rad : ∀ x : R3, q x = q₀ ‖x‖) (hq_cont : Continuous q)
    (hq_int : Integrable q volume) (hFq_int : Integrable (𝓕 q) volume)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1) (x : R3) :
    radialBornBackscatterRecon (fun k => bornBackscatter 3 q k θ₀) x = q x := by
  unfold radialBornBackscatterRecon
  have heq : (fun ξ : R3 => -bornBackscatter 3 q (π * ‖ξ‖) θ₀) = 𝓕 q := by
    funext ξ
    exact (fourier_radial_eq_neg_bornBackscatter hq_rad hθ₀ ξ).symm
  rw [heq]
  exact congrFun (hq_cont.fourierInv_fourier_eq hq_int hFq_int) x

/-- **Single-Direction Radial Born Backscattering Exact `L²` Isometry & Stability (3D):**
for ANY radial potential `q(x) = q₀(‖x‖)` in `L¹ ∩ L²(ℝ³)` and ANY SINGLE fixed unit direction
`θ₀ ∈ S²`,
$$\int_0^\infty k^2 \|B_q^{\mathrm{Born}}(k, \theta_0)\|^2\,dk
  = \frac{\pi^2}{4} \int_{\mathbb{R}^3} \|q(x)\|^2\,dx.$$ -/
theorem radial_bornBackscatter_L2_isometry_single_dir {q : R3 → ℂ} {q₀ : ℝ → ℂ}
    (hq_rad : ∀ x : R3, q x = q₀ ‖x‖) (hq1 : Integrable q volume) (hq2 : MemLp q 2 volume)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1) :
    ∫ k in Ioi (0 : ℝ), k ^ 2 * ‖bornBackscatter 3 q k θ₀‖ ^ 2 =
      (π ^ 2 / 4) * ∫ x : R3, ‖q x‖ ^ 2 := by
  rw [← integral_norm_sq_fourier_eq hq1 hq2,
    integral_R3_spherical_axis θ₀ hθ₀ (fun ξ => ‖𝓕 q ξ‖ ^ 2)]
  set S : Set (ℝ × ℝ × ℝ) :=
    {p | 0 < p.1 ∧ 0 < p.2.1 ∧ p.2.1 < 2 * π ∧ 0 < p.2.2 ∧ p.2.2 < π}
  have hS_eq : S = Ioi (0 : ℝ) ×ˢ (Ioo 0 (2 * π) ×ˢ Ioo 0 π) := by
    ext p; simp [S, and_assoc]
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]; exact measurableSet_Ioi.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  have hcongr :
      ∫ p in S, (p.1 ^ 2 * Real.sin p.2.2 : ℝ) • ‖𝓕 q (sphericalPoint θ₀ hθ₀ p.1 p.2.1 p.2.2)‖ ^ 2 =
      ∫ p in Ioi (0 : ℝ) ×ˢ (Ioo 0 (2 * π) ×ˢ Ioo 0 π),
        (p.1 ^ 2 * ‖bornBackscatter 3 q (π * p.1) θ₀‖ ^ 2) * (1 * Real.sin p.2.2) := by
    rw [← hS_eq]
    refine setIntegral_congr_fun hS_meas fun p hp => ?_
    rw [fourier_radial_eq_neg_bornBackscatter hq_rad hθ₀, norm_neg,
      norm_sphericalPoint θ₀ hθ₀ hp.1.le, smul_eq_mul]
    ring
  rw [hcongr]
  have hprod1 :
      ∫ p in Ioi (0 : ℝ) ×ˢ (Ioo 0 (2 * π) ×ˢ Ioo 0 π),
        (p.1 ^ 2 * ‖bornBackscatter 3 q (π * p.1) θ₀‖ ^ 2) * (1 * Real.sin p.2.2) =
      (∫ r in Ioi (0 : ℝ), r ^ 2 * ‖bornBackscatter 3 q (π * r) θ₀‖ ^ 2) *
      (∫ a in Ioo (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) π, (1 : ℝ) * Real.sin a.2) :=
    setIntegral_prod_mul (f := fun r : ℝ => r ^ 2 * ‖bornBackscatter 3 q (π * r) θ₀‖ ^ 2)
      (g := fun a : ℝ × ℝ => (1 : ℝ) * Real.sin a.2) (Ioi (0 : ℝ)) (Ioo 0 (2 * π) ×ˢ Ioo 0 π)
  have hprod2 :
      ∫ a in Ioo (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) π, (1 : ℝ) * Real.sin a.2 =
      (∫ _ in Ioo (0 : ℝ) (2 * π), (1 : ℝ)) * (∫ u in Ioo (0 : ℝ) π, Real.sin u) :=
    setIntegral_prod_mul (f := fun _ : ℝ => (1 : ℝ)) (g := fun u : ℝ => Real.sin u)
      (Ioo (0 : ℝ) (2 * π)) (Ioo (0 : ℝ) π)
  rw [hprod1, hprod2]
  have hphi : ∫ _ in Ioo (0 : ℝ) (2 * π), (1 : ℝ) = 2 * π := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * π)]
  have hu : ∫ u in Ioo (0 : ℝ) π, Real.sin u = 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_sin, Real.cos_zero, Real.cos_pi]
    ring
  rw [hphi, hu]
  -- Change variable `k = π * r` on `Ioi 0`: `∫_0^∞ r² |B(π r)|² dr = π⁻³ ∫_0^∞ k² |B(k)|² dk`!
  have hsub : ∫ r in Ioi (0 : ℝ), r ^ 2 * ‖bornBackscatter 3 q (π * r) θ₀‖ ^ 2 =
      π⁻¹ ^ 3 * ∫ k in Ioi (0 : ℝ), k ^ 2 * ‖bornBackscatter 3 q k θ₀‖ ^ 2 := by
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun k : ℝ => k ^ 2 * ‖bornBackscatter 3 q k θ₀‖ ^ 2) (0 : ℝ) Real.pi_pos
    rw [mul_zero] at hcomp
    have hlhs : ∫ r in Ioi (0 : ℝ), (π * r) ^ 2 * ‖bornBackscatter 3 q (π * r) θ₀‖ ^ 2 =
        π ^ 2 * ∫ r in Ioi (0 : ℝ), r ^ 2 * ‖bornBackscatter 3 q (π * r) θ₀‖ ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      ring
    rw [hlhs] at hcomp
    have hpi_ne : π ≠ 0 := Real.pi_ne_zero
    calc ∫ r in Ioi (0 : ℝ), r ^ 2 * ‖bornBackscatter 3 q (π * r) θ₀‖ ^ 2
        = π⁻¹ ^ 2 * (π ^ 2 * ∫ r in Ioi (0 : ℝ), r ^ 2 * ‖bornBackscatter 3 q (π * r) θ₀‖ ^ 2) := by
            rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hpi_ne, one_pow, one_mul]
      _ = π⁻¹ ^ 2 * (π⁻¹ • ∫ k in Ioi (0 : ℝ), k ^ 2 * ‖bornBackscatter 3 q k θ₀‖ ^ 2) := by
            rw [hcomp]
      _ = π⁻¹ ^ 3 * ∫ k in Ioi (0 : ℝ), k ^ 2 * ‖bornBackscatter 3 q k θ₀‖ ^ 2 := by
            rw [smul_eq_mul]; ring
  rw [hsub]
  have hpi_ne : π ≠ 0 := Real.pi_ne_zero
  field_simp [hpi_ne]
  ring

end RadialAndSpherical3D

/-! ## Section 3: Exact 3D Nonlinear Schrödinger Lippmann–Schwinger Backscattering -/

section NonlinearSchrodinger3D

/-- Pointwise 3D outgoing Schrödinger volume-integral operator (no `k²` factor, corresponding to
`(-Δ + q) u = k² u`):
$$(T_{k, q} u)(x) = -\int_X G_k(x - y)\,q(y)\,u(y)\,dy.$$ -/
def schrodingerVolumeRaw (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    (q : SupportedL2 X hX) (u : LInfR3 X) (x : R3) : ℂ :=
  -∫ y in X, helmholtzGreen3D k (x - y) * ((q : L2R 3) y * u y)

lemma schrodingerVolumeRaw_norm_le (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (q : SupportedL2 X hX) (u : LInfR3 X) {x : R3} (hx : x ∈ X) :
    ‖schrodingerVolumeRaw k q u x‖ ≤ Real.sqrt (R / (2 * π)) * ‖q‖ * ‖u‖ := by
  unfold schrodingerVolumeRaw
  rw [norm_neg]
  exact (integrable_helmholtzGreen_mul k hR hXsub q u hx).2

lemma aestronglyMeasurable_schrodingerVolumeRaw (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    (q : SupportedL2 X hX) (u : LInfR3 X) :
    AEStronglyMeasurable (schrodingerVolumeRaw k q u) ((volume : Measure R3).restrict X) := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hG_prod : Measurable (fun p : R3 × R3 => helmholtzGreen3D k (p.1 - p.2)) :=
    (measurable_helmholtzGreen3D k).comp (measurable_fst.sub measurable_snd)
  have hqu_prod : AEStronglyMeasurable (fun p : R3 × R3 => (q : L2R 3) p.2 * u p.2)
      (μX.prod μX) :=
    ((Lp.aestronglyMeasurable (q : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)).comp_snd
  have hint_mble : AEStronglyMeasurable
      (fun x : R3 => ∫ y, helmholtzGreen3D k (x - y) * ((q : L2R 3) y * u y) ∂μX) μX :=
    (hG_prod.aestronglyMeasurable.mul hqu_prod).integral_prod_right'
  exact hint_mble.neg

lemma memLp_schrodingerVolumeRaw (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (q : SupportedL2 X hX) (u : LInfR3 X) :
    MemLp (schrodingerVolumeRaw k q u) ∞ ((volume : Measure R3).restrict X) := by
  have hmeas := aestronglyMeasurable_schrodingerVolumeRaw k q u
  have hae : ∀ᵐ x ∂((volume : Measure R3).restrict X),
      ‖schrodingerVolumeRaw k q u x‖ ≤ Real.sqrt (R / (2 * π)) * ‖q‖ * ‖u‖ := by
    filter_upwards [ae_restrict_mem hX] with x hx
    exact schrodingerVolumeRaw_norm_le k hR hXsub q u hx
  have hle : eLpNorm (schrodingerVolumeRaw k q u) ∞ ((volume : Measure R3).restrict X) ≤
      ENNReal.ofReal (Real.sqrt (R / (2 * π)) * ‖q‖ * ‖u‖) := by
    rw [eLpNorm_exponent_top hmeas]
    exact eLpNormEssSup_le_of_ae_bound hae
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

/-- **Frequency-Independent 3D Schrödinger Lippmann–Schwinger Volume Operator**
`T_{k, q} : L^∞(X) →L[ℂ] L^∞(X)` with uniform-in-frequency operator norm bound
`‖T_{k, q}‖ ≤ √(R / (2π)) ‖q‖₂` across ALL `k ∈ ℝ`! -/
def schrodingerVolumeOp (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (q : SupportedL2 X hX) : LInfR3 X →L[ℂ] LInfR3 X :=
  LinearMap.mkContinuous
    { toFun := fun u => (memLp_schrodingerVolumeRaw k hR hXsub q u).toLp
        (schrodingerVolumeRaw k q u)
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(memLp_schrodingerVolumeRaw k hR hXsub q (u + v)).coeFn_toLp,
          Lp.coeFn_add
            ((memLp_schrodingerVolumeRaw k hR hXsub q u).toLp (schrodingerVolumeRaw k q u))
            ((memLp_schrodingerVolumeRaw k hR hXsub q v).toLp (schrodingerVolumeRaw k q v)),
          (memLp_schrodingerVolumeRaw k hR hXsub q u).coeFn_toLp,
          (memLp_schrodingerVolumeRaw k hR hXsub q v).coeFn_toLp,
          ae_restrict_mem hX] with x h1 h2 h3 h4 hx
        rw [h1, h2, Pi.add_apply, h3, h4]
        unfold schrodingerVolumeRaw
        have hcongr : (fun y : R3 => helmholtzGreen3D k (x - y) * ((q : L2R 3) y * (u + v) y))
            =ᵐ[(volume : Measure R3).restrict X]
            fun y : R3 =>
              helmholtzGreen3D k (x - y) * ((q : L2R 3) y * u y) +
              helmholtzGreen3D k (x - y) * ((q : L2R 3) y * v y) := by
          filter_upwards [Lp.coeFn_add u v] with y hy
          rw [hy, Pi.add_apply]; ring
        rw [integral_congr_ae hcongr,
          integral_add (integrable_helmholtzGreen_mul k hR hXsub q u hx).1
            (integrable_helmholtzGreen_mul k hR hXsub q v hx).1, neg_add]
      map_smul' := fun c u => by
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [(memLp_schrodingerVolumeRaw k hR hXsub q (c • u)).coeFn_toLp,
          Lp.coeFn_smul c
            ((memLp_schrodingerVolumeRaw k hR hXsub q u).toLp (schrodingerVolumeRaw k q u)),
          (memLp_schrodingerVolumeRaw k hR hXsub q u).coeFn_toLp] with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3]
        unfold schrodingerVolumeRaw
        have hcongr : (fun y : R3 => helmholtzGreen3D k (x - y) * ((q : L2R 3) y * (c • u) y))
            =ᵐ[(volume : Measure R3).restrict X]
            fun y : R3 => c * (helmholtzGreen3D k (x - y) * ((q : L2R 3) y * u y)) := by
          filter_upwards [Lp.coeFn_smul c u] with y hy
          rw [hy, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hcongr, integral_const_mul, smul_eq_mul]; ring }
    (Real.sqrt (R / (2 * π)) * ‖q‖)
    fun u => by
      change ‖(memLp_schrodingerVolumeRaw k hR hXsub q u).toLp (schrodingerVolumeRaw k q u)‖ ≤ _
      rw [Lp.norm_toLp, eLpNorm_exponent_top (aestronglyMeasurable_schrodingerVolumeRaw k q u)]
      have hae : ∀ᵐ x ∂((volume : Measure R3).restrict X),
          ‖schrodingerVolumeRaw k q u x‖ ≤ Real.sqrt (R / (2 * π)) * ‖q‖ * ‖u‖ := by
        filter_upwards [ae_restrict_mem hX] with x hx
        exact schrodingerVolumeRaw_norm_le k hR hXsub q u hx
      have hle := eLpNormEssSup_le_of_ae_bound hae
      calc (eLpNormEssSup (schrodingerVolumeRaw k q u) ((volume : Measure R3).restrict X)).toReal
          ≤ (ENNReal.ofReal (Real.sqrt (R / (2 * π)) * ‖q‖ * ‖u‖)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        _ = Real.sqrt (R / (2 * π)) * ‖q‖ * ‖u‖ :=
            ENNReal.toReal_ofReal (by positivity)

lemma schrodingerVolumeOp_coeFn (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (q : SupportedL2 X hX) (u : LInfR3 X) :
    (schrodingerVolumeOp k hX hR hXsub q u : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
      schrodingerVolumeRaw k q u := by
  simp only [schrodingerVolumeOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact (memLp_schrodingerVolumeRaw k hR hXsub q u).coeFn_toLp

theorem norm_schrodingerVolumeOp_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (q : SupportedL2 X hX) :
    ‖schrodingerVolumeOp k hX hR hXsub q‖ ≤ Real.sqrt (R / (2 * π)) * ‖q‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

lemma schrodingerVolumeOp_sub (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (q₁ q₂ : SupportedL2 X hX) (u : LInfR3 X) :
    schrodingerVolumeOp k hX hR hXsub q₁ u - schrodingerVolumeOp k hX hR hXsub q₂ u =
      schrodingerVolumeOp k hX hR hXsub (q₁ - q₂) u := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (schrodingerVolumeOp k hX hR hXsub q₁ u)
      (schrodingerVolumeOp k hX hR hXsub q₂ u),
    schrodingerVolumeOp_coeFn k hX hR hXsub q₁ u,
    schrodingerVolumeOp_coeFn k hX hR hXsub q₂ u,
    schrodingerVolumeOp_coeFn k hX hR hXsub (q₁ - q₂) u,
    ae_restrict_mem hX] with x hsub h1 h2 h12 hx
  rw [hsub, Pi.sub_apply, h1, h2, h12]
  unfold schrodingerVolumeRaw
  have hcongr : (fun y : R3 =>
        helmholtzGreen3D k (x - y) * (((q₁ - q₂ : SupportedL2 X hX) : L2R 3) y * u y))
      =ᵐ[(volume : Measure R3).restrict X]
      fun y : R3 =>
        helmholtzGreen3D k (x - y) * ((q₁ : L2R 3) y * u y) -
        helmholtzGreen3D k (x - y) * ((q₂ : L2R 3) y * u y) := by
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (q₁ : L2R 3) (q₂ : L2R 3))] with y hy
    change helmholtzGreen3D k (x - y) * (((q₁ : L2R 3) - (q₂ : L2R 3)) y * u y) = _
    rw [hy, Pi.sub_apply]; ring
  rw [integral_congr_ae hcongr,
    integral_sub (integrable_helmholtzGreen_mul k hR hXsub q₁ u hx).1
      (integrable_helmholtzGreen_mul k hR hXsub q₂ u hx).1]
  ring

/-- **Total 3D Outgoing Schrödinger Wavefield** solving the Lippmann–Schwinger equation
`u = u₀ + T_{k, q} u` via the uniformly convergent Neumann series
`∑' n, (T_{k, q}^n) u₀` for every `k ∈ ℝ`, `θ ∈ ℝ³`, and `q` with `√(R / (2π)) ‖q‖₂ < 1`. -/
def schrodingerTotalField (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (q : SupportedL2 X hX) : LInfR3 X :=
  ∑' n : ℕ, ((schrodingerVolumeOp k hX hR hXsub q ^ n) (incidentPlaneWave k θ X))

lemma summable_schrodingerNeumann (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (q : SupportedL2 X hX) (hq : Real.sqrt (R / (2 * π)) * ‖q‖ < 1) :
    Summable
      (fun n : ℕ => (schrodingerVolumeOp k hX hR hXsub q ^ n) (incidentPlaneWave k θ X)) := by
  set r : ℝ := Real.sqrt (R / (2 * π)) * ‖q‖
  have hr_nn : 0 ≤ r := by positivity
  refine Summable.of_norm_bounded (g := fun n : ℕ => r ^ n) (summable_geometric_of_lt_one hr_nn hq)
    fun n => ?_
  by_cases hn : n = 0
  · subst hn
    simp only [pow_zero, one_apply_eq_self]
    exact norm_incidentPlaneWave_le_one k θ X
  · calc ‖(schrodingerVolumeOp k hX hR hXsub q ^ n) (incidentPlaneWave k θ X)‖
        ≤ ‖schrodingerVolumeOp k hX hR hXsub q ^ n‖ * ‖incidentPlaneWave k θ X‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖schrodingerVolumeOp k hX hR hXsub q‖ ^ n * 1 :=
          mul_le_mul (norm_pow_le' _ (Nat.pos_of_ne_zero hn))
            (norm_incidentPlaneWave_le_one k θ X) (norm_nonneg _) (by positivity)
      _ ≤ r ^ n * 1 :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (norm_schrodingerVolumeOp_le k hX hR hXsub q) n)
            zero_le_one
      _ = r ^ n := mul_one _

/-- **Uniform-in-Frequency 3D Schrödinger Lippmann–Schwinger Equation & Uniqueness:**
for EVERY `k ∈ ℝ`, EVERY `θ ∈ ℝ³`, and EVERY `q` with `√(R / (2π)) ‖q‖₂ < 1`,
`schrodingerTotalField` is the unique `L^∞(X)` solution to `u = u₀ + T_{k, q} u`, with uniform
bound `‖u‖_∞ ≤ (1 - √(R / (2π)) ‖q‖₂)⁻¹`. -/
theorem schrodingerTotalField_eq_ls (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (q : SupportedL2 X hX) (hq : Real.sqrt (R / (2 * π)) * ‖q‖ < 1) :
    schrodingerTotalField k θ hX hR hXsub q =
      incidentPlaneWave k θ X +
        schrodingerVolumeOp k hX hR hXsub q (schrodingerTotalField k θ hX hR hXsub q) := by
  set T := schrodingerVolumeOp k hX hR hXsub q
  set u₀ := incidentPlaneWave k θ X
  have hsum : Summable (fun n : ℕ => (T ^ n) u₀) :=
    summable_schrodingerNeumann k θ hX hR hXsub q hq
  unfold schrodingerTotalField
  conv_lhs => rw [hsum.tsum_eq_zero_add, pow_zero, one_apply_eq_self]
  congr 1
  rw [T.map_tsum hsum]
  refine tsum_congr fun n => ?_
  rw [pow_succ']
  rfl

theorem schrodingerTotalField_unique (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (q : SupportedL2 X hX) (hq : Real.sqrt (R / (2 * π)) * ‖q‖ < 1)
    {u : LInfR3 X}
    (hu : u = incidentPlaneWave k θ X + schrodingerVolumeOp k hX hR hXsub q u) :
    u = schrodingerTotalField k θ hX hR hXsub q := by
  set T := schrodingerVolumeOp k hX hR hXsub q
  set uStar := schrodingerTotalField k θ hX hR hXsub q
  have hdiff : u - uStar = T (u - uStar) := by
    rw [map_sub]
    have heq := schrodingerTotalField_eq_ls k θ hX hR hXsub q hq
    calc u - uStar = (incidentPlaneWave k θ X + T u) - (incidentPlaneWave k θ X + T uStar) := by
            rw [← hu, ← heq]
      _ = T u - T uStar := by abel
  have hnorm : ‖u - uStar‖ ≤ (Real.sqrt (R / (2 * π)) * ‖q‖) * ‖u - uStar‖ := by
    calc ‖u - uStar‖ = ‖T (u - uStar)‖ := congrArg norm hdiff
      _ ≤ ‖T‖ * ‖u - uStar‖ := T.le_opNorm _
      _ ≤ (Real.sqrt (R / (2 * π)) * ‖q‖) * ‖u - uStar‖ :=
          mul_le_mul_of_nonneg_right (norm_schrodingerVolumeOp_le k hX hR hXsub q) (norm_nonneg _)
  have hzero : ‖u - uStar‖ = 0 := by nlinarith [norm_nonneg (u - uStar)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

theorem norm_schrodingerTotalField_le (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (q : SupportedL2 X hX) (hq : Real.sqrt (R / (2 * π)) * ‖q‖ < 1) :
    ‖schrodingerTotalField k θ hX hR hXsub q‖ ≤ (1 - Real.sqrt (R / (2 * π)) * ‖q‖)⁻¹ := by
  set T := schrodingerVolumeOp k hX hR hXsub q
  set u := schrodingerTotalField k θ hX hR hXsub q
  have heq := schrodingerTotalField_eq_ls k θ hX hR hXsub q hq
  have h1 : ‖u‖ ≤ 1 + (Real.sqrt (R / (2 * π)) * ‖q‖) * ‖u‖ := by
    calc ‖u‖ = ‖incidentPlaneWave k θ X + T u‖ := congrArg norm heq
      _ ≤ ‖incidentPlaneWave k θ X‖ + ‖T u‖ := norm_add_le _ _
      _ ≤ 1 + ‖T‖ * ‖u‖ := add_le_add (norm_incidentPlaneWave_le_one k θ X) (T.le_opNorm u)
      _ ≤ 1 + (Real.sqrt (R / (2 * π)) * ‖q‖) * ‖u‖ :=
          add_le_add le_rfl
            (mul_le_mul_of_nonneg_right (norm_schrodingerVolumeOp_le k hX hR hXsub q)
              (norm_nonneg u))
  have hpos : 0 < 1 - Real.sqrt (R / (2 * π)) * ‖q‖ := by linarith
  have h2 : (1 - Real.sqrt (R / (2 * π)) * ‖q‖) * ‖u‖ ≤ 1 := by linarith
  have h3 : ‖u‖ ≤ 1 / (1 - Real.sqrt (R / (2 * π)) * ‖q‖) := (le_div_iff₀' hpos).mpr h2
  simpa only [one_div] using h3

theorem norm_schrodingerTotalField_sub_le (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X)
    {R η : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (hη : η < 1)
    {q₁ q₂ : SupportedL2 X hX}
    (hq₁ : Real.sqrt (R / (2 * π)) * ‖q₁‖ ≤ η) (hq₂ : Real.sqrt (R / (2 * π)) * ‖q₂‖ ≤ η) :
    ‖schrodingerTotalField k θ hX hR hXsub q₁ - schrodingerTotalField k θ hX hR hXsub q₂‖ ≤
      Real.sqrt (R / (2 * π)) * (1 - η)⁻¹ ^ 2 * ‖q₁ - q₂‖ := by
  set u₁ := schrodingerTotalField k θ hX hR hXsub q₁
  set u₂ := schrodingerTotalField k θ hX hR hXsub q₂
  set T₁ := schrodingerVolumeOp k hX hR hXsub q₁
  set T₂ := schrodingerVolumeOp k hX hR hXsub q₂
  have hq₁_lt : Real.sqrt (R / (2 * π)) * ‖q₁‖ < 1 := lt_of_le_of_lt hq₁ hη
  have hq₂_lt : Real.sqrt (R / (2 * π)) * ‖q₂‖ < 1 := lt_of_le_of_lt hq₂ hη
  have heq₁ := schrodingerTotalField_eq_ls k θ hX hR hXsub q₁ hq₁_lt
  have heq₂ := schrodingerTotalField_eq_ls k θ hX hR hXsub q₂ hq₂_lt
  have hdiff : u₁ - u₂ = T₁ (u₁ - u₂) + schrodingerVolumeOp k hX hR hXsub (q₁ - q₂) u₂ := by
    rw [map_sub, ← schrodingerVolumeOp_sub k hX hR hXsub q₁ q₂ u₂]
    calc u₁ - u₂ = (incidentPlaneWave k θ X + T₁ u₁) - (incidentPlaneWave k θ X + T₂ u₂) := by
            rw [← heq₁, ← heq₂]
      _ = (T₁ u₁ - T₁ u₂) + (T₁ u₂ - T₂ u₂) := by abel
  have hpos : 0 < 1 - η := by linarith
  have hu₂_bd : ‖u₂‖ ≤ (1 - η)⁻¹ := by
    refine (norm_schrodingerTotalField_le k θ hX hR hXsub q₂ hq₂_lt).trans ?_
    exact inv_anti₀ hpos (by linarith)
  have h1 : ‖u₁ - u₂‖ ≤ η * ‖u₁ - u₂‖ + Real.sqrt (R / (2 * π)) * ‖q₁ - q₂‖ * (1 - η)⁻¹ := by
    calc ‖u₁ - u₂‖
        = ‖T₁ (u₁ - u₂) + schrodingerVolumeOp k hX hR hXsub (q₁ - q₂) u₂‖ := congrArg norm hdiff
      _ ≤ ‖T₁ (u₁ - u₂)‖ + ‖schrodingerVolumeOp k hX hR hXsub (q₁ - q₂) u₂‖ := norm_add_le _ _
      _ ≤ ‖T₁‖ * ‖u₁ - u₂‖ + ‖schrodingerVolumeOp k hX hR hXsub (q₁ - q₂)‖ * ‖u₂‖ :=
          add_le_add (T₁.le_opNorm _) ((schrodingerVolumeOp k hX hR hXsub (q₁ - q₂)).le_opNorm _)
      _ ≤ η * ‖u₁ - u₂‖ + (Real.sqrt (R / (2 * π)) * ‖q₁ - q₂‖) * (1 - η)⁻¹ := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_right
              ((norm_schrodingerVolumeOp_le k hX hR hXsub q₁).trans hq₁) (norm_nonneg _)
          · exact mul_le_mul (norm_schrodingerVolumeOp_le k hX hR hXsub (q₁ - q₂)) hu₂_bd
              (norm_nonneg _) (by positivity)
  have h2 : (1 - η) * ‖u₁ - u₂‖ ≤ Real.sqrt (R / (2 * π)) * ‖q₁ - q₂‖ * (1 - η)⁻¹ := by linarith
  have h3 : ‖u₁ - u₂‖ ≤ (Real.sqrt (R / (2 * π)) * ‖q₁ - q₂‖ * (1 - η)⁻¹) / (1 - η) :=
    (le_div_iff₀' hpos).mpr h2
  calc ‖u₁ - u₂‖ ≤ (Real.sqrt (R / (2 * π)) * ‖q₁ - q₂‖ * (1 - η)⁻¹) / (1 - η) := h3
    _ = Real.sqrt (R / (2 * π)) * (1 - η)⁻¹ ^ 2 * ‖q₁ - q₂‖ := by ring

/-- **Exact 3D Nonlinear Schrödinger Backscattering Amplitude** (`ω = -θ`):
$$B_q^{\mathrm{nl}}(k, \theta)
  = -\int_X e^{i k \langle x, \theta\rangle} q(x)\,u_q(x; k, \theta)\,dx.$$ -/
def nonlinearBackscatter3D (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (q : SupportedL2 X hX) : ℂ :=
  -∫ x in X, planeWaveFun k θ x * ((q : L2R 3) x * schrodingerTotalField k θ hX hR hXsub q x)

/-- Multiple-scattering nonlinear remainder `R_q^nl(k, θ) = B_q^nl(k, θ) - B_q^Born(k, θ)`. -/
def nonlinearBackscatterRem3D (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (q : SupportedL2 X hX) : ℂ :=
  -∫ x in X, planeWaveFun k θ x *
    ((q : L2R 3) x * (schrodingerTotalField k θ hX hR hXsub q - incidentPlaneWave k θ X) x)

lemma integrable_planeWave_mul_q_u (k : ℝ) (θ : R3) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (q : SupportedL2 X hX) (u : LInfR3 X) :
    Integrable (fun x : R3 => planeWaveFun k θ x * ((q : L2R 3) x * u x))
      ((volume : Measure R3).restrict X) ∧
    ‖∫ x in X, planeWaveFun k θ x * ((q : L2R 3) x * u x)‖ ≤
      Real.sqrt (4 * π / 3 * R ^ 3) * ‖q‖ * ‖u‖ := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hmeas : AEStronglyMeasurable
      (fun x : R3 => planeWaveFun k θ x * ((q : L2R 3) x * u x)) μX :=
    (continuous_planeWaveFun k θ).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (q : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u))
  have hvol_le : μX univ ≤ ENNReal.ofReal (4 * π / 3 * R ^ 3) := by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hXsub).trans (le_of_eq (volume_closedBall_R3 0 hR.le))
  have hHolder : ∫⁻ x, ‖planeWaveFun k θ x * ((q : L2R 3) x * u x)‖ₑ ∂μX ≤
      ENNReal.ofReal (Real.sqrt (4 * π / 3 * R ^ 3) * ‖q‖ * ‖u‖) := by
    have heq_enorm : (fun x : R3 => ‖planeWaveFun k θ x * ((q : L2R 3) x * u x)‖ₑ) =
        fun x : R3 => ‖(q : L2R 3) x * u x‖ₑ := by
      ext x
      rw [eNorm_mul, ← ofReal_norm (planeWaveFun k θ x), norm_planeWaveFun,
        ENNReal.ofReal_one, one_mul]
    rw [heq_enorm]
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μX Real.HolderConjugate.two_two
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
      ((Lp.aestronglyMeasurable (q : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)).eNorm
    have h1' : ∫⁻ x, ‖(q : L2R 3) x * u x‖ₑ ∂μX ≤
        (∫⁻ _ : R3, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) *
          (∫⁻ x, ‖(q : L2R 3) x * u x‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) := by
      simpa only [Pi.mul_apply, one_mul] using h1
    have hconst_sq : (∫⁻ _ : R3, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (Real.sqrt (4 * π / 3 * R ^ 3)) := by
      simp only [ENNReal.one_rpow, lintegral_const, one_mul]
      calc (μX univ) ^ (1 / 2 : ℝ)
          ≤ (ENNReal.ofReal (4 * π / 3 * R ^ 3)) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hvol_le (by norm_num)
        _ = ENNReal.ofReal ((4 * π / 3 * R ^ 3) ^ (1 / 2 : ℝ)) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)
        _ = ENNReal.ofReal (Real.sqrt (4 * π / 3 * R ^ 3)) := by rw [Real.sqrt_eq_rpow]
    calc ∫⁻ x, ‖(q : L2R 3) x * u x‖ₑ ∂μX
        ≤ (∫⁻ _ : R3, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) *
            (∫⁻ x, ‖(q : L2R 3) x * u x‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) := h1'
      _ ≤ ENNReal.ofReal (Real.sqrt (4 * π / 3 * R ^ 3)) *
            (ENNReal.ofReal ‖q‖ * ENNReal.ofReal ‖u‖) :=
          mul_le_mul' hconst_sq (lintegral_eNorm_sq_mul_le q u)
      _ = ENNReal.ofReal (Real.sqrt (4 * π / 3 * R ^ 3) * ‖q‖ * ‖u‖) := by
          rw [← ENNReal.ofReal_mul (norm_nonneg q), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
            mul_assoc]
  refine ⟨⟨hmeas, lt_of_le_of_lt hHolder ENNReal.ofReal_lt_top⟩, ?_⟩
  calc ‖∫ x in X, planeWaveFun k θ x * ((q : L2R 3) x * u x)‖
      ≤ ∫ x in X, ‖planeWaveFun k θ x * ((q : L2R 3) x * u x)‖ := norm_integral_le_integral_norm _
    _ = (∫⁻ x, ‖planeWaveFun k θ x * ((q : L2R 3) x * u x)‖ₑ ∂μX).toReal :=
        integral_norm_eq_lintegral_eNorm hmeas
    _ ≤ (ENNReal.ofReal (Real.sqrt (4 * π / 3 * R ^ 3) * ‖q‖ * ‖u‖)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hHolder
    _ = Real.sqrt (4 * π / 3 * R ^ 3) * ‖q‖ * ‖u‖ :=
        ENNReal.toReal_ofReal (by positivity)

/-- **Exact Decomposition of 3D Nonlinear Backscattering into First Born + Multiple-Scattering
Remainder:** `nonlinearBackscatter3D = bornBackscatter 3 q + nonlinearBackscatterRem3D`. -/
theorem nonlinearBackscatter3D_eq_born_add_rem (k : ℝ) (θ : R3) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (q : SupportedL2 X hX) :
    nonlinearBackscatter3D k θ hX hR hXsub q =
      bornBackscatter 3 ((q : L2R 3) : R3 → ℂ) k θ +
        nonlinearBackscatterRem3D k θ hX hR hXsub q := by
  set u := schrodingerTotalField k θ hX hR hXsub q
  set u₀ := incidentPlaneWave k θ X
  have hborn_X : bornBackscatter 3 ((q : L2R 3) : R3 → ℂ) k θ =
      -∫ x in X, planeWaveFun k θ x * ((q : L2R 3) x * u₀ x) := by
    unfold bornBackscatter
    congr 1
    rw [← integral_indicator hX]
    have hproj : spatialProj X hX (q : L2R 3) = (q : L2R 3) :=
      (mem_supportedL2_iff X hX (q : L2R 3)).mp q.2
    have hsupp : ((q : L2R 3) : R3 → ℂ) =ᵐ[volume] X.indicator ((q : L2R 3) : R3 → ℂ) := by
      have h1 := spatialProj_coeFn X hX (q : L2R 3)
      rwa [hproj] at h1
    have hu₀ : (u₀ : R3 → ℂ) =ᵐ[volume.restrict X] planeWaveFun k θ :=
      incidentPlaneWave_coeFn k θ X
    have hu₀' : ∀ᵐ x : R3 ∂volume, x ∈ X → (u₀ : R3 → ℂ) x = planeWaveFun k θ x :=
      (ae_restrict_iff' hX).mp hu₀
    refine integral_congr_ae ?_
    filter_upwards [hsupp, hu₀'] with x hxs hxu
    by_cases hx : x ∈ X
    · rw [indicator_of_mem hx, hxu hx]
      unfold planeWaveFun
      have hexp2 : Complex.exp (Complex.I * ((2 * k * ⟪x, θ⟫_ℝ : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (k : ℂ) * (⟪x, θ⟫_ℝ : ℂ)) *
            Complex.exp (Complex.I * (k : ℂ) * (⟪x, θ⟫_ℝ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp2]; ring
    · rw [indicator_of_notMem hx, hxs, indicator_of_notMem hx, mul_zero]
  rw [hborn_X]
  unfold nonlinearBackscatter3D nonlinearBackscatterRem3D
  have hsplit : (fun x : R3 => planeWaveFun k θ x * ((q : L2R 3) x * u x))
      =ᵐ[(volume : Measure R3).restrict X]
      fun x : R3 =>
        planeWaveFun k θ x * ((q : L2R 3) x * u₀ x) +
        planeWaveFun k θ x * ((q : L2R 3) x * (u - u₀) x) := by
    filter_upwards [Lp.coeFn_sub u u₀] with x hx
    rw [hx, Pi.sub_apply]; ring
  rw [integral_congr_ae hsplit,
    integral_add (integrable_planeWave_mul_q_u k θ hR hXsub q u₀).1
      (integrable_planeWave_mul_q_u k θ hR hXsub q (u - u₀)).1]
  ring

/-- **Uniform-in-Frequency Quadratic Lipschitz Bound on the 3D Nonlinear Backscattering
Multiple-Scattering Remainder:** whenever `√(R / (2π)) ‖q_j‖₂ ≤ η < 1`, for ALL `k ∈ ℝ` and ALL
`θ ∈ ℝ³`,
$$\|R_{q_1}^{\mathrm{nl}}(k, \theta) - R_{q_2}^{\mathrm{nl}}(k, \theta)\|
  \le \sqrt{\frac{4\pi}{3} R^3}\,\frac{\eta(2 - \eta)}{(1 - \eta)^2}\,\|q_1 - q_2\|_{L^2}.$$ -/
theorem norm_nonlinearBackscatterRem3D_sub_le (k : ℝ) (θ : R3) {X : Set R3}
    (hX : MeasurableSet X) {R η : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hη_nn : 0 ≤ η) (hη : η < 1) {q₁ q₂ : SupportedL2 X hX}
    (hq₁ : Real.sqrt (R / (2 * π)) * ‖q₁‖ ≤ η) (hq₂ : Real.sqrt (R / (2 * π)) * ‖q₂‖ ≤ η) :
    ‖nonlinearBackscatterRem3D k θ hX hR hXsub q₁ -
      nonlinearBackscatterRem3D k θ hX hR hXsub q₂‖ ≤
      Real.sqrt (4 * π / 3 * R ^ 3) * (η * (2 - η) / (1 - η) ^ 2) * ‖q₁ - q₂‖ := by
  set u₁ := schrodingerTotalField k θ hX hR hXsub q₁
  set u₂ := schrodingerTotalField k θ hX hR hXsub q₂
  set u₀ := incidentPlaneWave k θ X
  have hq₁_lt : Real.sqrt (R / (2 * π)) * ‖q₁‖ < 1 := lt_of_le_of_lt hq₁ hη
  have hpos : 0 < 1 - η := by linarith
  have hu₁_rem : ‖u₁ - u₀‖ ≤ η / (1 - η) := by
    have heq : u₁ - u₀ = schrodingerVolumeOp k hX hR hXsub q₁ u₁ := by
      have h := schrodingerTotalField_eq_ls k θ hX hR hXsub q₁ hq₁_lt
      exact sub_eq_of_eq_add' h
    calc ‖u₁ - u₀‖ = ‖schrodingerVolumeOp k hX hR hXsub q₁ u₁‖ := congrArg norm heq
      _ ≤ ‖schrodingerVolumeOp k hX hR hXsub q₁‖ * ‖u₁‖ :=
          (schrodingerVolumeOp k hX hR hXsub q₁).le_opNorm u₁
      _ ≤ η * (1 - η)⁻¹ :=
          mul_le_mul ((norm_schrodingerVolumeOp_le k hX hR hXsub q₁).trans hq₁)
            ((norm_schrodingerTotalField_le k θ hX hR hXsub q₁ hq₁_lt).trans
              (inv_anti₀ hpos (by linarith)))
            (norm_nonneg _) hη_nn
      _ = η / (1 - η) := by rw [div_eq_mul_inv]
  have hu_diff := norm_schrodingerTotalField_sub_le k θ hX hR hXsub hη hq₁ hq₂
  unfold nonlinearBackscatterRem3D
  have hsub_int :
      (-∫ x in X, planeWaveFun k θ x * ((q₁ : L2R 3) x * (u₁ - u₀) x)) -
        (-∫ x in X, planeWaveFun k θ x * ((q₂ : L2R 3) x * (u₂ - u₀) x)) =
      -(∫ x in X, planeWaveFun k θ x * (((q₁ - q₂ : SupportedL2 X hX) : L2R 3) x * (u₁ - u₀) x)) -
        (∫ x in X, planeWaveFun k θ x * ((q₂ : L2R 3) x * (u₁ - u₂) x)) := by
    have hcongr :
        (fun x : R3 =>
          planeWaveFun k θ x * ((q₁ : L2R 3) x * (u₁ - u₀) x) -
          planeWaveFun k θ x * ((q₂ : L2R 3) x * (u₂ - u₀) x))
        =ᵐ[(volume : Measure R3).restrict X]
        fun x : R3 =>
          planeWaveFun k θ x * (((q₁ - q₂ : SupportedL2 X hX) : L2R 3) x * (u₁ - u₀) x) +
          planeWaveFun k θ x * ((q₂ : L2R 3) x * (u₁ - u₂) x) := by
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (q₁ : L2R 3) (q₂ : L2R 3)),
        Lp.coeFn_sub u₁ u₀, Lp.coeFn_sub u₂ u₀, Lp.coeFn_sub u₁ u₂] with x hq h1 h2 h12
      change planeWaveFun k θ x * ((q₁ : L2R 3) x * (u₁ - u₀) x) -
          planeWaveFun k θ x * ((q₂ : L2R 3) x * (u₂ - u₀) x) =
        planeWaveFun k θ x * (((q₁ : L2R 3) - (q₂ : L2R 3)) x * (u₁ - u₀) x) +
        planeWaveFun k θ x * ((q₂ : L2R 3) x * (u₁ - u₂) x)
      rw [hq, h1, h2, h12, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]
      ring
    have heq := integral_sub
      (integrable_planeWave_mul_q_u k θ hR hXsub q₁ (u₁ - u₀)).1
      (integrable_planeWave_mul_q_u k θ hR hXsub q₂ (u₂ - u₀)).1
    rw [integral_congr_ae hcongr,
      integral_add (integrable_planeWave_mul_q_u k θ hR hXsub (q₁ - q₂) (u₁ - u₀)).1
        (integrable_planeWave_mul_q_u k θ hR hXsub q₂ (u₁ - u₂)).1] at heq
    linear_combination heq
  rw [hsub_int]
  have hb1 := (integrable_planeWave_mul_q_u k θ hR hXsub (q₁ - q₂) (u₁ - u₀)).2
  have hb2 := (integrable_planeWave_mul_q_u k θ hR hXsub q₂ (u₁ - u₂)).2
  calc ‖-(∫ x in X, planeWaveFun k θ x *
            (((q₁ - q₂ : SupportedL2 X hX) : L2R 3) x * (u₁ - u₀) x)) -
          (∫ x in X, planeWaveFun k θ x * ((q₂ : L2R 3) x * (u₁ - u₂) x))‖
      ≤ ‖-(∫ x in X, planeWaveFun k θ x *
            (((q₁ - q₂ : SupportedL2 X hX) : L2R 3) x * (u₁ - u₀) x))‖ +
        ‖∫ x in X, planeWaveFun k θ x * ((q₂ : L2R 3) x * (u₁ - u₂) x)‖ := norm_sub_le _ _
    _ = ‖∫ x in X, planeWaveFun k θ x *
            (((q₁ - q₂ : SupportedL2 X hX) : L2R 3) x * (u₁ - u₀) x)‖ +
        ‖∫ x in X, planeWaveFun k θ x * ((q₂ : L2R 3) x * (u₁ - u₂) x)‖ := by rw [norm_neg]
    _ ≤ Real.sqrt (4 * π / 3 * R ^ 3) * ‖q₁ - q₂‖ * ‖u₁ - u₀‖ +
        Real.sqrt (4 * π / 3 * R ^ 3) * ‖q₂‖ * ‖u₁ - u₂‖ := add_le_add hb1 hb2
    _ ≤ Real.sqrt (4 * π / 3 * R ^ 3) * ‖q₁ - q₂‖ * (η / (1 - η)) +
        Real.sqrt (4 * π / 3 * R ^ 3) * ‖q₂‖ *
          (Real.sqrt (R / (2 * π)) * (1 - η)⁻¹ ^ 2 * ‖q₁ - q₂‖) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_left hu₁_rem (by positivity)
        · exact mul_le_mul_of_nonneg_left hu_diff (by positivity)
    _ ≤ Real.sqrt (4 * π / 3 * R ^ 3) * ‖q₁ - q₂‖ * (η / (1 - η)) +
        Real.sqrt (4 * π / 3 * R ^ 3) * η * ((1 - η)⁻¹ ^ 2 * ‖q₁ - q₂‖) := by
        refine add_le_add le_rfl ?_
        have hre : Real.sqrt (4 * π / 3 * R ^ 3) * ‖q₂‖ *
            (Real.sqrt (R / (2 * π)) * (1 - η)⁻¹ ^ 2 * ‖q₁ - q₂‖) =
            Real.sqrt (4 * π / 3 * R ^ 3) * (Real.sqrt (R / (2 * π)) * ‖q₂‖) *
              ((1 - η)⁻¹ ^ 2 * ‖q₁ - q₂‖) := by ring
        rw [hre]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hq₂ (Real.sqrt_nonneg _)) (by positivity)
    _ = Real.sqrt (4 * π / 3 * R ^ 3) * (η * (2 - η) / (1 - η) ^ 2) * ‖q₁ - q₂‖ := by
        field_simp [hpos.ne']; ring

/-- **Exact Convergent Born Series for 3D Nonlinear Backscattering:**
for every `q` with `√(R / (2π)) ‖q‖₂ < 1`, `k ∈ ℝ`, and `θ ∈ ℝ³`, the full nonlinear
backscattering amplitude is the exact convergent sum of its `n`-th order Born scattering terms. -/
theorem nonlinearBackscatter3D_born_series (k : ℝ) (θ : R3) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (q : SupportedL2 X hX) (hq : Real.sqrt (R / (2 * π)) * ‖q‖ < 1) :
    HasSum
      (fun n : ℕ =>
        -∫ x in X, planeWaveFun k θ x *
          ((q : L2R 3) x *
            ((schrodingerVolumeOp k hX hR hXsub q ^ n) (incidentPlaneWave k θ X)) x))
      (nonlinearBackscatter3D k θ hX hR hXsub q) := by
  let Λ : LInfR3 X →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun u => -∫ x in X, planeWaveFun k θ x * ((q : L2R 3) x * u x)
        map_add' := fun u v => by
          have hcongr : (fun x : R3 => planeWaveFun k θ x * ((q : L2R 3) x * (u + v) x))
              =ᵐ[(volume : Measure R3).restrict X]
              fun x : R3 =>
                planeWaveFun k θ x * ((q : L2R 3) x * u x) +
                planeWaveFun k θ x * ((q : L2R 3) x * v x) := by
            filter_upwards [Lp.coeFn_add u v] with x hx; rw [hx, Pi.add_apply]; ring
          rw [integral_congr_ae hcongr,
            integral_add (integrable_planeWave_mul_q_u k θ hR hXsub q u).1
              (integrable_planeWave_mul_q_u k θ hR hXsub q v).1, neg_add]
        map_smul' := fun c u => by
          simp only [RingHom.id_apply, smul_eq_mul]
          have hcongr : (fun x : R3 => planeWaveFun k θ x * ((q : L2R 3) x * (c • u) x))
              =ᵐ[(volume : Measure R3).restrict X]
              fun x : R3 => c * (planeWaveFun k θ x * ((q : L2R 3) x * u x)) := by
            filter_upwards [Lp.coeFn_smul c u] with x hx
            rw [hx, Pi.smul_apply, smul_eq_mul]; ring
          rw [integral_congr_ae hcongr, integral_const_mul]; ring }
      (Real.sqrt (4 * π / 3 * R ^ 3) * ‖q‖)
      fun u => by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [norm_neg]
        exact (integrable_planeWave_mul_q_u k θ hR hXsub q u).2
  have hsum := summable_schrodingerNeumann k θ hX hR hXsub q hq
  exact Λ.hasSum hsum.hasSum

/-- **Exact Rotational Covariance & Radial Angular Independence of Nonlinear Backscattering:**
for a radial potential `q` supported on `closedBall 0 R` (`q(Q x) = q(x)` a.e. for every linear
isometry `Q : R3 ≃ₗᵢ[ℝ] R3`), the full nonlinear 3D backscattering amplitude `B_q^nl(k, θ)` is
completely independent of the unit look direction `θ ∈ S²`! -/
theorem nonlinearBackscatter3D_radial_indep_theta (k : ℝ) {R : ℝ} (hR : 0 < R)
    (q : SupportedL2 (closedBall (0 : R3) R) isClosed_closedBall.measurableSet)
    (hq : Real.sqrt (R / (2 * π)) * ‖q‖ < 1)
    (hrad : ∀ Q : R3 ≃ₗᵢ[ℝ] R3,
      ∀ᵐ x : R3 ∂(volume.restrict (closedBall (0 : R3) R)),
        ((q : L2R 3) : R3 → ℂ) (Q x) = ((q : L2R 3) : R3 → ℂ) x)
    {θ₁ θ₂ : R3} (hθ₁ : ‖θ₁‖ = 1) (hθ₂ : ‖θ₂‖ = 1) :
    nonlinearBackscatter3D k θ₁ isClosed_closedBall.measurableSet hR Subset.rfl q =
      nonlinearBackscatter3D k θ₂ isClosed_closedBall.measurableSet hR Subset.rfl q := by
  set B : Set R3 := closedBall (0 : R3) R
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  let Q : R3 ≃ₗᵢ[ℝ] R3 := (orthoMapFromE3 θ₁ hθ₁).symm.trans (orthoMapFromE3 θ₂ hθ₂)
  have hQ_θ : Q θ₁ = θ₂ := by
    dsimp only [Q]
    rw [LinearIsometryEquiv.trans_apply]
    have h1 : (orthoMapFromE3 θ₁ hθ₁).symm θ₁ = e3R3 := by
      apply (orthoMapFromE3 θ₁ hθ₁).injective
      rw [LinearIsometryEquiv.apply_symm_apply, orthoMapFromE3_apply_e3]
    rw [h1, orthoMapFromE3_apply_e3]
  have hQ_pre : Q ⁻¹' B = B := by
    ext x; simp [B, mem_closedBall, dist_zero_right]
  have hQ_mp : MeasurePreserving Q (volume.restrict B) (volume.restrict B) := by
    have h1 := Q.measurePreserving.restrict_preimage hB
    rwa [hQ_pre] at h1
  set u₂ := schrodingerTotalField k θ₂ hB hR Subset.rfl q
  have hcomp_mem : MemLp (fun x : R3 => (u₂ : R3 → ℂ) (Q x)) ∞ (volume.restrict B) :=
    (Lp.memLp u₂).comp_measurePreserving hQ_mp
  set v : LInfR3 B := hcomp_mem.toLp (fun x : R3 => (u₂ : R3 → ℂ) (Q x))
  have hv_coe : (v : R3 → ℂ) =ᵐ[volume.restrict B] fun x => (u₂ : R3 → ℂ) (Q x) :=
    hcomp_mem.coeFn_toLp
  have hv_ls : v = incidentPlaneWave k θ₁ B + schrodingerVolumeOp k hB hR Subset.rfl q v := by
    apply Lp.ext
    have hu₂_ls := schrodingerTotalField_eq_ls k θ₂ hB hR Subset.rfl q hq
    have hu₂_ae : ∀ᵐ y : R3 ∂volume.restrict B,
        (u₂ : R3 → ℂ) y = planeWaveFun k θ₂ y + schrodingerVolumeRaw k q u₂ y := by
      have h1 : (u₂ : R3 → ℂ) =ᵐ[volume.restrict B]
          ((incidentPlaneWave k θ₂ B + schrodingerVolumeOp k hB hR Subset.rfl q u₂ : LInfR3 B) :
            R3 → ℂ) := by rw [← hu₂_ls]
      filter_upwards [h1,
        Lp.coeFn_add (incidentPlaneWave k θ₂ B) (schrodingerVolumeOp k hB hR Subset.rfl q u₂),
        incidentPlaneWave_coeFn k θ₂ B,
        schrodingerVolumeOp_coeFn k hB hR Subset.rfl q u₂] with y hy1 hy2 hy3 hy4
      rw [hy1, hy2, Pi.add_apply, hy3, hy4]
    have hu₂_Q : ∀ᵐ x : R3 ∂volume.restrict B,
        (u₂ : R3 → ℂ) (Q x) = planeWaveFun k θ₂ (Q x) + schrodingerVolumeRaw k q u₂ (Q x) :=
      hQ_mp.quasiMeasurePreserving.ae hu₂_ae
    filter_upwards [hv_coe, hu₂_Q,
      Lp.coeFn_add (incidentPlaneWave k θ₁ B) (schrodingerVolumeOp k hB hR Subset.rfl q v),
      incidentPlaneWave_coeFn k θ₁ B,
      schrodingerVolumeOp_coeFn k hB hR Subset.rfl q v] with x hxv hxu hadd hpw hTv
    rw [hxv, hxu, hadd, Pi.add_apply, hpw, hTv]
    congr 1
    · unfold planeWaveFun; rw [← hQ_θ, Q.inner_map_map]
    · unfold schrodingerVolumeRaw
      congr 1
      have hchg := hQ_mp.integral_comp Q.toHomeomorph.measurableEmbedding
        (fun z : R3 => helmholtzGreen3D k (Q x - z) * ((q : L2R 3) z * u₂ z))
      rw [← hchg]
      refine integral_congr_ae ?_
      filter_upwards [hrad Q, hv_coe] with y hqy hyv
      have hG : helmholtzGreen3D k (Q x - Q y) = helmholtzGreen3D k (x - y) := by
        unfold helmholtzGreen3D
        rw [← map_sub, Q.norm_map]
      rw [hG, hqy, hyv]
  have hu₁_eq_v : schrodingerTotalField k θ₁ hB hR Subset.rfl q = v :=
    (schrodingerTotalField_unique k θ₁ hB hR Subset.rfl q hq hv_ls).symm
  unfold nonlinearBackscatter3D
  congr 1
  rw [hu₁_eq_v]
  have hchg := hQ_mp.integral_comp Q.toHomeomorph.measurableEmbedding
    (fun z : R3 => planeWaveFun k θ₂ z * ((q : L2R 3) z * u₂ z))
  rw [← hchg]
  refine integral_congr_ae ?_
  filter_upwards [hrad Q, hv_coe] with x hqx hxv
  have hpw : planeWaveFun k θ₂ (Q x) = planeWaveFun k θ₁ x := by
    unfold planeWaveFun; rw [← hQ_θ, Q.inner_map_map]
  rw [hpw, hqx, hxv]

end NonlinearSchrodinger3D


/-! ## Section 4: High-Frequency `O(1/|k|)` Nonlinear-to-Born Asymptotics & Eskin–Ralston /
Stefanov Small-Potential Nonlinear Backscattering Uniqueness & Stability -/

section HighFreqAndNonlinearUniqueness

/-- **Exact 3D Spherical-IBP High-Frequency Green–Plane-Wave Estimate:**
for every `C¹` potential `q : R3 → ℂ` supported in `closedBall 0 R` (`R > 0`) with
`‖q x‖ ≤ M₀` and `‖fderiv ℝ q x‖ ≤ M₁`, every `y ∈ closedBall 0 R`, every unit vector `θ ∈ S²`,
and every `k ≠ 0`:
$$\left\|\int_{\overline{B}(0, R)} G_k(x - y)\,q(x)\,e^{i k\langle x, \theta\rangle}\,dx\right\|
  \le \frac{2 R M_0 + \pi R^2 M_1}{|k|}.$$ -/
theorem norm_green_planeWave_integral_le_inv_k {R M₀ M₁ : ℝ} (hR : 0 < R)
    (_hM₀ : 0 ≤ M₀) (_hM₁ : 0 ≤ M₁) {q : R3 → ℂ} (hq_c1 : ContDiff ℝ 1 q)
    (hq_supp : ∀ x : R3, R < ‖x‖ → q x = 0)
    (hq_bd : ∀ x : R3, ‖q x‖ ≤ M₀) (hq_grad : ∀ x : R3, ‖fderiv ℝ q x‖ ≤ M₁)
    {y : R3} (hy : y ∈ closedBall (0 : R3) R) {θ : R3} (hθ : ‖θ‖ = 1)
    {k : ℝ} (hk : k ≠ 0) :
    ‖∫ x in closedBall (0 : R3) R, helmholtzGreen3D k (x - y) * (q x * planeWaveFun k θ x)‖ ≤
      (2 * R * M₀ + π * R ^ 2 * M₁) / |k| := by
  have hy_norm : ‖y‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hy
  -- Step 1: Extend to all of `R3`, translate `z = x - y`, and switch to spherical coordinates!
  have hfull : ∫ x in closedBall (0 : R3) R,
        helmholtzGreen3D k (x - y) * (q x * planeWaveFun k θ x) =
      ∫ x : R3, helmholtzGreen3D k (x - y) * (q x * planeWaveFun k θ x) := by
    rw [← integral_indicator isClosed_closedBall.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : x ∈ closedBall (0 : R3) R
    · rw [indicator_of_mem hx]
    · rw [mem_closedBall, dist_zero_right, not_le] at hx
      rw [indicator_of_notMem (by rwa [mem_closedBall, dist_zero_right, not_le]),
        hq_supp x hx, zero_mul, mul_zero]
  have htrans : ∫ x : R3, helmholtzGreen3D k (x - y) * (q x * planeWaveFun k θ x) =
      ∫ z : R3, helmholtzGreen3D k z * (q (y + z) * planeWaveFun k θ (y + z)) := by
    have h1 := integral_add_left_eq_self (μ := (volume : Measure R3))
      (fun x : R3 => helmholtzGreen3D k (x - y) * (q x * planeWaveFun k θ x)) y
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    have heq : y + z - y = z := by abel
    rw [heq]
  rw [hfull, htrans, integral_R3_spherical_axis θ hθ]
  set S : Set (ℝ × ℝ × ℝ) :=
    {p | 0 < p.1 ∧ 0 < p.2.1 ∧ p.2.1 < 2 * π ∧ 0 < p.2.2 ∧ p.2.2 < π}
  have hS_eq : S = Ioi (0 : ℝ) ×ˢ (Ioo 0 (2 * π) ×ˢ Ioo 0 π) := by
    ext p; simp [S, and_assoc]
  set S₂ : Set (ℝ × ℝ × ℝ) := Ioc (0 : ℝ) (2 * R) ×ˢ (Ioo 0 (2 * π) ×ˢ Ioo 0 π)
  have hS_to_S₂ :
      ∫ p in S, (p.1 ^ 2 * Real.sin p.2.2 : ℝ) •
        (helmholtzGreen3D k (sphericalPoint θ hθ p.1 p.2.1 p.2.2) *
          (q (y + sphericalPoint θ hθ p.1 p.2.1 p.2.2) *
            planeWaveFun k θ (y + sphericalPoint θ hθ p.1 p.2.1 p.2.2))) =
      ∫ p in S₂, (p.1 ^ 2 * Real.sin p.2.2 : ℝ) •
        (helmholtzGreen3D k (sphericalPoint θ hθ p.1 p.2.1 p.2.2) *
          (q (y + sphericalPoint θ hθ p.1 p.2.1 p.2.2) *
            planeWaveFun k θ (y + sphericalPoint θ hθ p.1 p.2.1 p.2.2))) := by
    have hsub : S₂ ⊆ S := by rw [hS_eq]; exact Set.prod_mono Ioc_subset_Ioi_self Subset.rfl
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero ?_ hsub ?_
    · rw [hS_eq]
      exact (measurableSet_Ioi.prod (measurableSet_Ioo.prod measurableSet_Ioo)).nullMeasurableSet
    · filter_upwards with p hp
      have hpS := hp.1
      have hp2 := hp.2
      have hr_gt : 2 * R < p.1 := by
        by_contra hle; push Not at hle
        exact hp2 ⟨⟨hpS.1, hle⟩, ⟨hpS.2.1, hpS.2.2.1⟩, ⟨hpS.2.2.2.1, hpS.2.2.2.2⟩⟩
      have hyz_gt : R < ‖y + sphericalPoint θ hθ p.1 p.2.1 p.2.2‖ := by
        have htri : ‖sphericalPoint θ hθ p.1 p.2.1 p.2.2‖ - ‖y‖ ≤
            ‖y + sphericalPoint θ hθ p.1 p.2.1 p.2.2‖ := by
          have h1 := norm_add_le (y + sphericalPoint θ hθ p.1 p.2.1 p.2.2) (-y)
          rw [add_neg_cancel_comm, norm_neg] at h1
          linarith
        rw [norm_sphericalPoint θ hθ hpS.1.le] at htri
        linarith
      rw [hq_supp _ hyz_gt, zero_mul, mul_zero, smul_zero]
  rw [hS_to_S₂]
  -- Simplify the integrand on `S₂` (where `r = p.1 > 0` cancels the `1 / r` in `G_k`)!
  set H : ℝ × ℝ × ℝ → ℂ := fun p =>
    (p.1 : ℂ) * Complex.exp (Complex.I * ((k * p.1 : ℝ) : ℂ)) *
      ((Real.sin p.2.2 : ℂ) * Complex.exp (Complex.I * ((k * p.1 * Real.cos p.2.2 : ℝ) : ℂ)) *
        q (y + sphericalPoint θ hθ p.1 p.2.1 p.2.2))
  have hS₂_eval :
      ∫ p in S₂, (p.1 ^ 2 * Real.sin p.2.2 : ℝ) •
        (helmholtzGreen3D k (sphericalPoint θ hθ p.1 p.2.1 p.2.2) *
          (q (y + sphericalPoint θ hθ p.1 p.2.1 p.2.2) *
            planeWaveFun k θ (y + sphericalPoint θ hθ p.1 p.2.1 p.2.2))) =
      (((4 * π : ℝ) : ℂ)⁻¹ * planeWaveFun k θ y) * ∫ p in S₂, H p := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun
      (measurableSet_Ioc.prod (measurableSet_Ioo.prod measurableSet_Ioo)) fun p hp => ?_
    unfold helmholtzGreen3D planeWaveFun
    rw [norm_sphericalPoint θ hθ hp.1.1.le, inner_add_left, inner_sphericalPoint_axis θ hθ,
      Complex.real_smul]
    have hexp_add :
        Complex.exp (Complex.I * (k : ℂ) * ((⟪y, θ⟫_ℝ + p.1 * Real.cos p.2.2 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * (⟪y, θ⟫_ℝ : ℂ)) *
        Complex.exp (Complex.I * ((k * p.1 * Real.cos p.2.2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp_add]
    have hrC : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.1.1.ne'
    have hpiC : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    dsimp only [H]
    push_cast
    have hexp_k : Complex.I * (k : ℂ) * (p.1 : ℂ) = Complex.I * ((k : ℂ) * (p.1 : ℂ)) := by ring
    rw [hexp_k]
    field_simp [hrC, hpiC]
  rw [hS₂_eval, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 4 * π), norm_planeWaveFun, mul_one]
  -- Step 2: Apply Fubini on `S₂ = Ioc 0 (2R) ×ˢ (Ioo 0 (2π) ×ˢ Ioo 0 π)`!
  have hsp_cont : Continuous (fun p : ℝ × ℝ × ℝ => sphericalPoint θ hθ p.1 p.2.1 p.2.2) := by
    unfold sphericalPoint
    refine (orthoMapFromE3 θ hθ).continuous.comp
      ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_))
    fin_cases i
    · exact ((continuous_fst.mul (Real.continuous_sin.comp continuous_snd.snd)).mul
        (Real.continuous_cos.comp continuous_snd.fst))
    · exact ((continuous_fst.mul (Real.continuous_sin.comp continuous_snd.snd)).mul
        (Real.continuous_sin.comp continuous_snd.fst))
    · exact continuous_fst.mul (Real.continuous_cos.comp continuous_snd.snd)
  have hH_cont : Continuous H := by
    dsimp only [H]
    refine ((Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_fst))))).mul ?_
    refine ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd.snd)).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_fst).mul
          (Real.continuous_cos.comp continuous_snd.snd)))))).mul ?_
    exact hq_c1.continuous.comp (continuous_const.add hsp_cont)
  have hH_int : IntegrableOn H S₂ (volume.prod volume) := by
    have hcomp : IsCompact (Icc (0 : ℝ) (2 * R) ×ˢ (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) π)) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    rw [← Measure.volume_eq_prod]
    refine (hH_cont.continuousOn.integrableOn_compact hcomp).mono_set ?_
    exact Set.prod_mono Ioc_subset_Icc_self (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod, setIntegral_prod _ hH_int]
  -- Step 3: For each `(r, φ)`, prove the exact `u ∈ [0, π]` IBP bound `≤ (2 M₀ + π r M₁) / |k|`!
  have hu_ibp : ∀ r ∈ Ioc (0 : ℝ) (2 * R), ∀ φ ∈ Ioo (0 : ℝ) (2 * π),
      ‖∫ u in Ioo (0 : ℝ) π, H (r, φ, u)‖ ≤ (2 * M₀ + π * r * M₁) / |k| := by
    intro r hr φ _
    have hr_pos : 0 < r := hr.1
    have hkr_ne : k * r ≠ 0 := mul_ne_zero hk hr_pos.ne'
    have hpull : ∫ u in Ioo (0 : ℝ) π, H (r, φ, u) =
        ((r : ℂ) * Complex.exp (Complex.I * ((k * r : ℝ) : ℂ))) *
        ∫ u in (0 : ℝ)..π,
          q (y + sphericalPoint θ hθ r φ u) *
            ((Real.sin u : ℂ) * Complex.exp (Complex.I * ((k * r * Real.cos u : ℝ) : ℂ))) := by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
      dsimp only [H]; ring
    rw [hpull, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    have hexp_kr : ‖Complex.exp (Complex.I * ((k * r : ℝ) : ℂ))‖ = 1 := by
      have ha : Complex.I * ((k * r : ℝ) : ℂ) = ((k * r : ℝ) : ℂ) * Complex.I := by ring
      rw [ha, Complex.norm_exp_ofReal_mul_I]
    rw [hexp_kr, mul_one]
    -- Apply `intervalIntegral.integral_mul_deriv_eq_deriv_mul` on `[0, π]`!
    let γ : ℝ → R3 := fun u => y + sphericalPoint θ hθ r φ u
    let γ' : ℝ → R3 := fun u =>
      orthoMapFromE3 θ hθ
        (WithLp.toLp 2 ![r * Real.cos u * Real.cos φ, r * Real.cos u * Real.sin φ, -r * Real.sin u])
    have hγ_deriv : ∀ u : ℝ, HasDerivAt γ (γ' u) u := fun u => by
      dsimp only [γ, γ', sphericalPoint]
      have hvec : HasDerivAt
          (fun t : ℝ => (WithLp.toLp 2
            ![r * Real.sin t * Real.cos φ, r * Real.sin t * Real.sin φ, r * Real.cos t] : R3))
          (WithLp.toLp 2
            ![r * Real.cos u * Real.cos φ, r * Real.cos u * Real.sin φ, -r * Real.sin u])
          u := by
        have hpi : HasDerivAt
            (fun t : ℝ => (![r * Real.sin t * Real.cos φ, r * Real.sin t * Real.sin φ,
              r * Real.cos t] : Fin 3 → ℝ))
            (![r * Real.cos u * Real.cos φ, r * Real.cos u * Real.sin φ, -r * Real.sin u] :
              Fin 3 → ℝ) u := by
          rw [hasDerivAt_pi]
          intro i
          fin_cases i
          · change HasDerivAt (fun t : ℝ => r * Real.sin t * Real.cos φ)
                (r * Real.cos u * Real.cos φ) u
            exact ((Real.hasDerivAt_sin u).const_mul r).mul_const (Real.cos φ)
          · change HasDerivAt (fun t : ℝ => r * Real.sin t * Real.sin φ)
                (r * Real.cos u * Real.sin φ) u
            exact ((Real.hasDerivAt_sin u).const_mul r).mul_const (Real.sin φ)
          · change HasDerivAt (fun t : ℝ => r * Real.cos t) (-r * Real.sin u) u
            convert (Real.hasDerivAt_cos u).const_mul r using 1; ring
        have hCLM := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt
          (x := ![r * Real.sin u * Real.cos φ, r * Real.sin u * Real.sin φ, r * Real.cos u])
        exact hCLM.comp_hasDerivAt u hpi
      have hQ := (orthoMapFromE3 θ hθ).toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt u hvec
      exact hQ.const_add y
    have hγ'_norm : ∀ u : ℝ, ‖γ' u‖ = r := fun u => by
      dsimp only [γ']
      rw [(orthoMapFromE3 θ hθ).norm_map]
      have hsq : ‖(WithLp.toLp 2
          ![r * Real.cos u * Real.cos φ, r * Real.cos u * Real.sin φ, -r * Real.sin u] : R3)‖ ^ 2 =
          r ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        change (r * Real.cos u * Real.cos φ) ^ 2 + (r * Real.cos u * Real.sin φ) ^ 2 +
            (-r * Real.sin u) ^ 2 = r ^ 2
        calc (r * Real.cos u * Real.cos φ) ^ 2 + (r * Real.cos u * Real.sin φ) ^ 2 +
              (-r * Real.sin u) ^ 2
            = r ^ 2 * Real.cos u ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) +
                r ^ 2 * Real.sin u ^ 2 := by ring
          _ = r ^ 2 * (Real.sin u ^ 2 + Real.cos u ^ 2) := by
              rw [Real.sin_sq_add_cos_sq φ, mul_one]; ring
          _ = r ^ 2 := by rw [Real.sin_sq_add_cos_sq u, mul_one]
      nlinarith [norm_nonneg (WithLp.toLp 2
        ![r * Real.cos u * Real.cos φ, r * Real.cos u * Real.sin φ, -r * Real.sin u] : R3)]
    let g : ℝ → ℂ := fun u => q (γ u)
    let g' : ℝ → ℂ := fun u => fderiv ℝ q (γ u) (γ' u)
    have hg_deriv : ∀ u ∈ [[(0 : ℝ), π]], HasDerivAt g (g' u) u := fun u _ =>
      (hq_c1.differentiable one_ne_zero (γ u)).hasFDerivAt.comp_hasDerivAt u (hγ_deriv u)
    let v : ℝ → ℂ := fun u =>
      (-(Complex.I * ((k * r : ℝ) : ℂ)))⁻¹ *
        Complex.exp (Complex.I * ((k * r * Real.cos u : ℝ) : ℂ))
    let v' : ℝ → ℂ := fun u =>
      (Real.sin u : ℂ) * Complex.exp (Complex.I * ((k * r * Real.cos u : ℝ) : ℂ))
    have hv_deriv : ∀ u ∈ [[(0 : ℝ), π]], HasDerivAt v (v' u) u := fun u _ => by
      have hcos : HasDerivAt (fun t : ℝ => ((k * r * Real.cos t : ℝ) : ℂ))
          ((-(k * r * Real.sin u) : ℝ) : ℂ) u := by
        have h1 : HasDerivAt (fun t : ℝ => k * r * Real.cos t) (-(k * r * Real.sin u)) u := by
          convert (Real.hasDerivAt_cos u).const_mul (k * r) using 1; ring
        exact h1.ofReal_comp
      have harg := hcos.const_mul Complex.I
      have hmul := harg.cexp.const_mul (-(Complex.I * ((k * r : ℝ) : ℂ)))⁻¹
      refine hmul.congr_deriv ?_
      have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      dsimp only [v']
      push_cast
      field_simp [hkC, hrC, Complex.I_ne_zero]
    have hg'_cont : Continuous g' := by
      dsimp only [g']
      have hγ_cont : Continuous γ := continuous_const.add (hsp_cont.comp
        ((continuous_const.prodMk (continuous_const.prodMk continuous_id))))
      have hγ'_cont : Continuous γ' := by
        dsimp only [γ']
        refine (orthoMapFromE3 θ hθ).continuous.comp
          ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_))
        fin_cases i
        · exact (continuous_const.mul Real.continuous_cos).mul continuous_const
        · exact (continuous_const.mul Real.continuous_cos).mul continuous_const
        · exact continuous_const.mul Real.continuous_sin
      exact ((hq_c1.continuous_fderiv one_ne_zero).comp hγ_cont).clm_apply hγ'_cont
    have hv'_cont : Continuous v' := by
      dsimp only [v']
      exact (Complex.continuous_ofReal.comp Real.continuous_sin).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.mul Real.continuous_cos))))
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hg_deriv hv_deriv
      (hg'_cont.intervalIntegrable 0 π) (hv'_cont.intervalIntegrable 0 π)
    have hv_norm : ∀ u : ℝ, ‖v u‖ = (|k| * r)⁻¹ := fun u => by
      dsimp only [v]
      rw [norm_mul, norm_inv, norm_neg, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hr_pos]
      have hexp : ‖Complex.exp (Complex.I * ((k * r * Real.cos u : ℝ) : ℂ))‖ = 1 := by
        have ha : Complex.I * ((k * r * Real.cos u : ℝ) : ℂ) =
            ((k * r * Real.cos u : ℝ) : ℂ) * Complex.I := by ring
        rw [ha, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, mul_one]
    have hg'_bd : ∀ u : ℝ, ‖g' u * v u‖ ≤ M₁ / |k| := fun u => by
      rw [norm_mul, hv_norm u]
      have h1 : ‖g' u‖ ≤ M₁ * r := by
        dsimp only [g']
        calc ‖fderiv ℝ q (γ u) (γ' u)‖ ≤ ‖fderiv ℝ q (γ u)‖ * ‖γ' u‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ M₁ * r := by rw [hγ'_norm u]; exact mul_le_mul_of_nonneg_right (hq_grad _) hr_pos.le
      calc ‖g' u‖ * (|k| * r)⁻¹ ≤ (M₁ * r) * (|k| * r)⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = M₁ / |k| := by field_simp [abs_pos.mpr hk |>.ne', hr_pos.ne']
    have hint_bd : ‖∫ u in (0 : ℝ)..π, g' u * v u‖ ≤ (M₁ / |k|) * π := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := M₁ / |k|)
        (f := fun u => g' u * v u) (a := (0 : ℝ)) (b := π) (fun u _ => hg'_bd u)
      simpa only [sub_zero, abs_of_pos Real.pi_pos] using h
    have htotal : ‖∫ u in (0 : ℝ)..π, g u * v' u‖ ≤
        2 * M₀ * (|k| * r)⁻¹ + (M₁ / |k|) * π := by
      rw [hibp]
      calc ‖g π * v π - g 0 * v 0 - ∫ u in (0 : ℝ)..π, g' u * v u‖
          ≤ ‖g π * v π - g 0 * v 0‖ + ‖∫ u in (0 : ℝ)..π, g' u * v u‖ := norm_sub_le _ _
        _ ≤ (‖g π * v π‖ + ‖g 0 * v 0‖) + (M₁ / |k|) * π :=
            add_le_add (norm_sub_le _ _) hint_bd
        _ ≤ (M₀ * (|k| * r)⁻¹ + M₀ * (|k| * r)⁻¹) + (M₁ / |k|) * π := by
            refine add_le_add (add_le_add ?_ ?_) le_rfl
            · rw [norm_mul, hv_norm]; exact mul_le_mul_of_nonneg_right (hq_bd _) (by positivity)
            · rw [norm_mul, hv_norm]; exact mul_le_mul_of_nonneg_right (hq_bd _) (by positivity)
        _ = 2 * M₀ * (|k| * r)⁻¹ + (M₁ / |k|) * π := by ring
    calc r * ‖∫ u in (0 : ℝ)..π, g u * v' u‖
        ≤ r * (2 * M₀ * (|k| * r)⁻¹ + (M₁ / |k|) * π) :=
          mul_le_mul_of_nonneg_left htotal hr_pos.le
      _ = (2 * M₀ + π * r * M₁) / |k| := by
          field_simp [abs_pos.mpr hk |>.ne', hr_pos.ne']
  -- Step 4: Integrate the `u`-IBP bound over `φ ∈ (0, 2π)` and `r ∈ (0, 2R)`!
  have hr_bd : ∀ r ∈ Ioc (0 : ℝ) (2 * R),
      ‖∫ a in Ioo (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) π, H (r, a.1, a.2)‖ ≤
        2 * π * ((2 * M₀ + π * r * M₁) / |k|) := by
    intro r hr
    have hH_r_int : IntegrableOn (fun a : ℝ × ℝ => H (r, a.1, a.2))
        (Ioo (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) π) (volume.prod volume) := by
      have hcomp : IsCompact (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) π) :=
        isCompact_Icc.prod isCompact_Icc
      have hcont : Continuous (fun a : ℝ × ℝ => H (r, a.1, a.2)) :=
        hH_cont.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
      rw [← Measure.volume_eq_prod]
      exact (hcont.continuousOn.integrableOn_compact hcomp).mono_set
        (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    rw [Measure.volume_eq_prod, setIntegral_prod _ hH_r_int]
    calc ‖∫ φ in Ioo (0 : ℝ) (2 * π), ∫ u in Ioo (0 : ℝ) π, H (r, φ, u)‖
        ≤ ∫ φ in Ioo (0 : ℝ) (2 * π), ‖∫ u in Ioo (0 : ℝ) π, H (r, φ, u)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ioo (0 : ℝ) (2 * π), (2 * M₀ + π * r * M₁) / |k| := by
          have hH_r_prod : Integrable (fun a : ℝ × ℝ => H (r, a.1, a.2))
              ((volume.restrict (Ioo (0 : ℝ) (2 * π))).prod (volume.restrict (Ioo (0 : ℝ) π))) := by
            rwa [Measure.prod_restrict]
          have hint_n : IntegrableOn (fun φ : ℝ => ‖∫ u in Ioo (0 : ℝ) π, H (r, φ, u)‖)
              (Ioo (0 : ℝ) (2 * π)) volume := hH_r_prod.integral_prod_left.norm
          have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (2 * π))) :=
            ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
          exact setIntegral_mono_on hint_n (integrable_const _) measurableSet_Ioo
            (fun φ hφ => hu_ibp r hr φ hφ)
      _ = 2 * π * ((2 * M₀ + π * r * M₁) / |k|) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * π)]
  have houter : ‖∫ r in Ioc (0 : ℝ) (2 * R),
      ∫ a in Ioo (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) π, H (r, a.1, a.2)‖ ≤
      4 * π * ((2 * R * M₀ + π * R ^ 2 * M₁) / |k|) := by
    have hH_prod : Integrable H
        ((volume.restrict (Ioc (0 : ℝ) (2 * R))).prod
          (volume.restrict (Ioo (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) π))) := by
      rwa [Measure.prod_restrict]
    have hint_outer : IntegrableOn
        (fun r : ℝ => ‖∫ a in Ioo (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) π, H (r, a.1, a.2)‖)
        (Ioc (0 : ℝ) (2 * R)) volume := hH_prod.integral_prod_left.norm
    have hint_rhs : IntegrableOn
        (fun r : ℝ => 2 * π * ((2 * M₀ + π * r * M₁) / |k|)) (Ioc (0 : ℝ) (2 * R)) volume := by
      have hcont : Continuous (fun r : ℝ => 2 * π * ((2 * M₀ + π * r * M₁) / |k|)) := by fun_prop
      exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    calc ‖∫ r in Ioc (0 : ℝ) (2 * R),
            ∫ a in Ioo (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) π, H (r, a.1, a.2)‖
        ≤ ∫ r in Ioc (0 : ℝ) (2 * R),
            ‖∫ a in Ioo (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) π, H (r, a.1, a.2)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ r in Ioc (0 : ℝ) (2 * R), 2 * π * ((2 * M₀ + π * r * M₁) / |k|) :=
          setIntegral_mono_on hint_outer hint_rhs measurableSet_Ioc hr_bd
      _ = ∫ r in (0 : ℝ)..(2 * R), 2 * π * ((2 * M₀ + π * r * M₁) / |k|) :=
          (intervalIntegral.integral_of_le (by linarith)).symm
      _ = 4 * π * ((2 * R * M₀ + π * R ^ 2 * M₁) / |k|) := by
          have hderiv : ∀ r ∈ [[(0 : ℝ), 2 * R]],
              HasDerivAt (fun t : ℝ => 2 * π * ((2 * M₀ * t + π * M₁ * t ^ 2 / 2) / |k|))
                (2 * π * ((2 * M₀ + π * r * M₁) / |k|)) r := fun r _ => by
            have h1 : HasDerivAt (fun t : ℝ => 2 * M₀ * t) (2 * M₀) r :=
              ((hasDerivAt_id r).const_mul (2 * M₀)).congr_deriv (mul_one _)
            have h2 : HasDerivAt (fun t : ℝ => π * M₁ * t ^ 2 / 2) (π * r * M₁) r :=
              (((hasDerivAt_pow 2 r).const_mul (π * M₁)).div_const 2).congr_deriv (by ring)
            exact ((h1.add h2).div_const |k|).const_mul (2 * π)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            ((by fun_prop : Continuous _).intervalIntegrable 0 (2 * R))]
          ring
  calc (4 * π)⁻¹ * ‖∫ r in Ioc (0 : ℝ) (2 * R),
          ∫ a in Ioo (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) π, H (r, a.1, a.2)‖
      ≤ (4 * π)⁻¹ * (4 * π * ((2 * R * M₀ + π * R ^ 2 * M₁) / |k|)) :=
        mul_le_mul_of_nonneg_left houter (by positivity)
    _ = (2 * R * M₀ + π * R ^ 2 * M₁) / |k| := by field_simp [Real.pi_ne_zero]

/-- **High-Frequency `O(1/|k|)` Nonlinear-to-Born Backscattering Asymptotic (3D):**
for EVERY `C¹` potential `q_fun : R3 → ℂ` supported in `closedBall 0 R` (`‖q_fun‖ ≤ M₀`,
`‖∇ q_fun‖ ≤ M₁`) represented in `SupportedL2 (closedBall 0 R)` with `√(R / (2π)) ‖q‖₂ < 1`,
EVERY unit look direction `θ ∈ S²`, and EVERY `k ≠ 0`, the ENTIRE infinite nonlinear
Lippmann–Schwinger backscattering remainder decays as `O(1 / |k|)`:
$$\|B_q^{\mathrm{nl}}(k, \theta) - B_q^{\mathrm{Born}}(k, \theta)\|
  \le \frac{\sqrt{\frac{4\pi}{3} R^3}\,\|q\|_2}{1 - \sqrt{\frac{R}{2\pi}}\,\|q\|_2} \cdot
      \frac{2 R M_0 + \pi R^2 M_1}{|k|}.$$ -/
theorem norm_nonlinearBackscatterRem3D_le_inv_k {R M₀ M₁ : ℝ} (hR : 0 < R)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (q : SupportedL2 (closedBall (0 : R3) R) isClosed_closedBall.measurableSet)
    (hq_lt : Real.sqrt (R / (2 * π)) * ‖q‖ < 1)
    {q_fun : R3 → ℂ} (hq_ae : ((q : L2R 3) : R3 → ℂ) =ᵐ[volume] q_fun)
    (hq_c1 : ContDiff ℝ 1 q_fun) (hq_supp : ∀ x : R3, R < ‖x‖ → q_fun x = 0)
    (hq_bd : ∀ x : R3, ‖q_fun x‖ ≤ M₀) (hq_grad : ∀ x : R3, ‖fderiv ℝ q_fun x‖ ≤ M₁)
    {θ : R3} (hθ : ‖θ‖ = 1) {k : ℝ} (hk : k ≠ 0) :
    ‖nonlinearBackscatterRem3D k θ isClosed_closedBall.measurableSet hR Subset.rfl q‖ ≤
      (Real.sqrt (4 * π / 3 * R ^ 3) * ‖q‖ / (1 - Real.sqrt (R / (2 * π)) * ‖q‖)) *
        ((2 * R * M₀ + π * R ^ 2 * M₁) / |k|) := by
  set B : Set R3 := closedBall (0 : R3) R
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  set μB : Measure R3 := (volume : Measure R3).restrict B
  set u := schrodingerTotalField k θ hB hR Subset.rfl q
  set u₀ := incidentPlaneWave k θ B
  have hu_rem : u - u₀ = schrodingerVolumeOp k hB hR Subset.rfl q u :=
    sub_eq_of_eq_add' (schrodingerTotalField_eq_ls k θ hB hR Subset.rfl q hq_lt)
  -- Express `nonlinearBackscatterRem3D` as a double integral on `B × B` and apply Fubini!
  set K : R3 × R3 → ℂ := fun p =>
    (q_fun p.1 * planeWaveFun k θ p.1) *
      (helmholtzGreen3D k (p.1 - p.2) * ((q : L2R 3) p.2 * u p.2))
  have hK_int : Integrable K (μB.prod μB) := by
    have hK_mble : AEStronglyMeasurable K (μB.prod μB) := by
      have hm1 : AEStronglyMeasurable (fun p : R3 × R3 => q_fun p.1 * planeWaveFun k θ p.1)
          (μB.prod μB) :=
        (hq_c1.continuous.mul (continuous_planeWaveFun k θ)).aestronglyMeasurable.comp_fst
      have hm2 : Measurable (fun p : R3 × R3 => helmholtzGreen3D k (p.1 - p.2)) :=
        (measurable_helmholtzGreen3D k).comp (measurable_fst.sub measurable_snd)
      have hm3 : AEStronglyMeasurable (fun p : R3 × R3 => (q : L2R 3) p.2 * u p.2)
          (μB.prod μB) :=
        ((Lp.aestronglyMeasurable (q : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)).comp_snd
      exact hm1.mul (hm2.aestronglyMeasurable.mul hm3)
    rw [integrable_prod_iff hK_mble]
    constructor
    · filter_upwards [ae_restrict_mem hB] with x hx
      have h1 := (integrable_helmholtzGreen_mul k hR Subset.rfl q u hx).1
      exact h1.const_mul (q_fun x * planeWaveFun k θ x)
    · have : IsFiniteMeasure μB :=
        ⟨by
          rw [Measure.restrict_apply_univ, volume_closedBall_R3 0 hR.le]
          exact ENNReal.ofReal_lt_top⟩
      refine (integrable_const (M₀ * (Real.sqrt (R / (2 * π)) * ‖q‖ * ‖u‖))).mono'
        (hK_mble.norm.integral_prod_right') ?_
      filter_upwards [ae_restrict_mem hB] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hpull : ∫ y, ‖K (x, y)‖ ∂μB =
          ‖q_fun x * planeWaveFun k θ x‖ *
            ∫ y, ‖helmholtzGreen3D k (x - y) * ((q : L2R 3) y * u y)‖ ∂μB := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only [K]; rw [norm_mul]
      rw [hpull, norm_mul, norm_planeWaveFun, mul_one]
      have hint_norm : ∫ y, ‖helmholtzGreen3D k (x - y) * ((q : L2R 3) y * u y)‖ ∂μB ≤
          Real.sqrt (R / (2 * π)) * ‖q‖ * ‖u‖ := by
        have hG_mble : Measurable (fun y : R3 => helmholtzGreen3D k (x - y)) :=
          (measurable_helmholtzGreen3D k).comp (measurable_const.sub measurable_id)
        have hqu_mble : AEStronglyMeasurable (fun y : R3 => (q : L2R 3) y * u y) μB :=
          (Lp.aestronglyMeasurable (q : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)
        have hprod_mble : AEStronglyMeasurable
            (fun y : R3 => helmholtzGreen3D k (x - y) * ((q : L2R 3) y * u y)) μB :=
          hG_mble.aestronglyMeasurable.mul hqu_mble
        rw [integral_norm_eq_lintegral_eNorm hprod_mble]
        have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μB Real.HolderConjugate.two_two
          hG_mble.eNorm.aemeasurable hqu_mble.eNorm
        have hG_sq : (∫⁻ y, ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℝ) ∂μB) ^ (1 / 2 : ℝ) ≤
            ENNReal.ofReal (Real.sqrt (R / (2 * π))) := by
          have hr2 : (fun y : R3 => ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℝ)) =
              fun y : R3 => ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℕ) := by
            ext y; exact ENNReal.rpow_two _
          rw [hr2]
          calc (∫⁻ y, ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℕ) ∂μB) ^ (1 / 2 : ℝ)
              ≤ (ENNReal.ofReal (R / (2 * π))) ^ (1 / 2 : ℝ) :=
                ENNReal.rpow_le_rpow
                  (lintegral_eNorm_sq_helmholtzGreen3D_sub_le k hB hR Subset.rfl hx) (by norm_num)
            _ = ENNReal.ofReal ((R / (2 * π)) ^ (1 / 2 : ℝ)) :=
                ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)
            _ = ENNReal.ofReal (Real.sqrt (R / (2 * π))) := by rw [Real.sqrt_eq_rpow]
        have hHolder : ∫⁻ y, ‖helmholtzGreen3D k (x - y) * ((q : L2R 3) y * u y)‖ₑ ∂μB ≤
            ENNReal.ofReal (Real.sqrt (R / (2 * π)) * ‖q‖ * ‖u‖) := by
          have hmul_eq : (fun y : R3 => ‖helmholtzGreen3D k (x - y) * ((q : L2R 3) y * u y)‖ₑ) =
              (fun y : R3 => ‖helmholtzGreen3D k (x - y)‖ₑ) *
              (fun y : R3 => ‖(q : L2R 3) y * u y‖ₑ) := by ext y; simp
          rw [hmul_eq]
          calc ∫⁻ y, ((fun y => ‖helmholtzGreen3D k (x - y)‖ₑ) *
                (fun y => ‖(q : L2R 3) y * u y‖ₑ)) y ∂μB
              ≤ (∫⁻ y, ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℝ) ∂μB) ^ (1 / 2 : ℝ) *
                  (∫⁻ y, ‖(q : L2R 3) y * u y‖ₑ ^ (2 : ℝ) ∂μB) ^ (1 / 2 : ℝ) := h1
            _ ≤ ENNReal.ofReal (Real.sqrt (R / (2 * π))) *
                  (ENNReal.ofReal ‖q‖ * ENNReal.ofReal ‖u‖) :=
                mul_le_mul' hG_sq (lintegral_eNorm_sq_mul_le q u)
            _ = ENNReal.ofReal (Real.sqrt (R / (2 * π)) * ‖q‖ * ‖u‖) := by
                rw [← ENNReal.ofReal_mul (norm_nonneg q),
                  ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_assoc]
        calc (∫⁻ y, ‖helmholtzGreen3D k (x - y) * ((q : L2R 3) y * u y)‖ₑ ∂μB).toReal
            ≤ (ENNReal.ofReal (Real.sqrt (R / (2 * π)) * ‖q‖ * ‖u‖)).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top hHolder
          _ = Real.sqrt (R / (2 * π)) * ‖q‖ * ‖u‖ := ENNReal.toReal_ofReal (by positivity)
      exact mul_le_mul (hq_bd x) hint_norm (integral_nonneg fun _ => norm_nonneg _) hM₀
  -- Rewrite `nonlinearBackscatterRem3D` via Fubini into `∫ y in B, (q y * u y) * (∫ x in B, ...)`.
  have hrem_eq : nonlinearBackscatterRem3D k θ hB hR Subset.rfl q =
      ∫ y in B, ((q : L2R 3) y * u y) *
        ∫ x in B, helmholtzGreen3D k (x - y) * (q_fun x * planeWaveFun k θ x) := by
    unfold nonlinearBackscatterRem3D
    have h1 : (-∫ x in B, planeWaveFun k θ x * ((q : L2R 3) x * (u - u₀) x)) =
        ∫ x in B, ∫ y in B, K (x, y) := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      have hT_coe : ((u - u₀ : LInfR3 B) : R3 → ℂ) =ᵐ[μB] schrodingerVolumeRaw k q u := by
        rw [hu_rem]; exact schrodingerVolumeOp_coeFn k hB hR Subset.rfl q u
      filter_upwards [hT_coe, ae_restrict_of_ae (s := B) hq_ae] with x hxu hxq
      rw [hxu, hxq]
      unfold schrodingerVolumeRaw
      rw [mul_neg, mul_neg, neg_neg, ← mul_assoc, mul_comm (planeWaveFun k θ x) (q_fun x),
        ← integral_const_mul]
    rw [h1, integral_integral_swap hK_int]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [K]
    ring
  rw [hrem_eq]
  set C_k : ℝ := (2 * R * M₀ + π * R ^ 2 * M₁) / |k|
  have hC_nn : 0 ≤ C_k := by dsimp only [C_k]; positivity
  -- Bound the outer integral over `y ∈ B` using `norm_green_planeWave_integral_le_inv_k`!
  have hnorm_inner : ∀ᵐ y : R3 ∂μB,
      ‖((q : L2R 3) y * u y) *
        ∫ x in B, helmholtzGreen3D k (x - y) * (q_fun x * planeWaveFun k θ x)‖ ≤
      C_k * ‖(q : L2R 3) y * u y‖ := by
    filter_upwards [ae_restrict_mem hB] with y hy
    rw [norm_mul, mul_comm C_k]
    exact mul_le_mul_of_nonneg_left
      (norm_green_planeWave_integral_le_inv_k hR hM₀ hM₁ hq_c1 hq_supp hq_bd hq_grad hy hθ hk)
      (norm_nonneg _)
  have hqu_norm_int : Integrable (fun y : R3 => ‖(q : L2R 3) y * u y‖) μB := by
    have h1 := (integrable_planeWave_mul_q_u k θ hR Subset.rfl q u).1.norm
    refine h1.congr (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [norm_mul, norm_planeWaveFun, one_mul]
  have hqu_norm_bd :
      ∫ y in B, ‖(q : L2R 3) y * u y‖ ≤ Real.sqrt (4 * π / 3 * R ^ 3) * ‖q‖ * ‖u‖ := by
    have hmeas : AEStronglyMeasurable (fun y : R3 => (q : L2R 3) y * u y) μB :=
      (Lp.aestronglyMeasurable (q : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)
    rw [integral_norm_eq_lintegral_eNorm hmeas]
    have hvol_le : μB univ ≤ ENNReal.ofReal (4 * π / 3 * R ^ 3) := by
      rw [Measure.restrict_apply_univ, volume_closedBall_R3 0 hR.le]
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μB Real.HolderConjugate.two_two
      (aemeasurable_const (b := (1 : ℝ≥0∞))) hmeas.eNorm
    have h1' : ∫⁻ y, ‖(q : L2R 3) y * u y‖ₑ ∂μB ≤
        (∫⁻ _ : R3, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μB) ^ (1 / 2 : ℝ) *
          (∫⁻ y, ‖(q : L2R 3) y * u y‖ₑ ^ (2 : ℝ) ∂μB) ^ (1 / 2 : ℝ) := by
      simpa only [Pi.mul_apply, one_mul] using h1
    have hconst_sq : (∫⁻ _ : R3, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μB) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (Real.sqrt (4 * π / 3 * R ^ 3)) := by
      simp only [ENNReal.one_rpow, lintegral_const, one_mul]
      calc (μB univ) ^ (1 / 2 : ℝ)
          ≤ (ENNReal.ofReal (4 * π / 3 * R ^ 3)) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hvol_le (by norm_num)
        _ = ENNReal.ofReal ((4 * π / 3 * R ^ 3) ^ (1 / 2 : ℝ)) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)
        _ = ENNReal.ofReal (Real.sqrt (4 * π / 3 * R ^ 3)) := by rw [Real.sqrt_eq_rpow]
    have hHolder : ∫⁻ y, ‖(q : L2R 3) y * u y‖ₑ ∂μB ≤
        ENNReal.ofReal (Real.sqrt (4 * π / 3 * R ^ 3) * ‖q‖ * ‖u‖) := by
      calc ∫⁻ y, ‖(q : L2R 3) y * u y‖ₑ ∂μB
          ≤ (∫⁻ _ : R3, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μB) ^ (1 / 2 : ℝ) *
              (∫⁻ y, ‖(q : L2R 3) y * u y‖ₑ ^ (2 : ℝ) ∂μB) ^ (1 / 2 : ℝ) := h1'
        _ ≤ ENNReal.ofReal (Real.sqrt (4 * π / 3 * R ^ 3)) *
              (ENNReal.ofReal ‖q‖ * ENNReal.ofReal ‖u‖) :=
            mul_le_mul' hconst_sq (lintegral_eNorm_sq_mul_le q u)
        _ = ENNReal.ofReal (Real.sqrt (4 * π / 3 * R ^ 3) * ‖q‖ * ‖u‖) := by
            rw [← ENNReal.ofReal_mul (norm_nonneg q),
              ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_assoc]
    calc (∫⁻ y, ‖(q : L2R 3) y * u y‖ₑ ∂μB).toReal
        ≤ (ENNReal.ofReal (Real.sqrt (4 * π / 3 * R ^ 3) * ‖q‖ * ‖u‖)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hHolder
      _ = Real.sqrt (4 * π / 3 * R ^ 3) * ‖q‖ * ‖u‖ := ENNReal.toReal_ofReal (by positivity)
  have houter_int : Integrable
      (fun y : R3 => ‖((q : L2R 3) y * u y) *
        ∫ x in B, helmholtzGreen3D k (x - y) * (q_fun x * planeWaveFun k θ x)‖) μB := by
    have h1 := hK_int.integral_prod_right.norm
    refine h1.congr (Eventually.of_forall fun y => ?_)
    dsimp only
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [K]; ring
  calc ‖∫ y in B, ((q : L2R 3) y * u y) *
          ∫ x in B, helmholtzGreen3D k (x - y) * (q_fun x * planeWaveFun k θ x)‖
      ≤ ∫ y in B, ‖((q : L2R 3) y * u y) *
          ∫ x in B, helmholtzGreen3D k (x - y) * (q_fun x * planeWaveFun k θ x)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y in B, C_k * ‖(q : L2R 3) y * u y‖ :=
        integral_mono_ae houter_int (hqu_norm_int.const_mul C_k) hnorm_inner
    _ = C_k * ∫ y in B, ‖(q : L2R 3) y * u y‖ := integral_const_mul _ _
    _ ≤ C_k * (Real.sqrt (4 * π / 3 * R ^ 3) * ‖q‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left hqu_norm_bd hC_nn
    _ ≤ C_k * (Real.sqrt (4 * π / 3 * R ^ 3) * ‖q‖ * (1 - Real.sqrt (R / (2 * π)) * ‖q‖)⁻¹) := by
        refine mul_le_mul_of_nonneg_left ?_ hC_nn
        exact mul_le_mul_of_nonneg_left
          (norm_schrodingerTotalField_le k θ hB hR Subset.rfl q hq_lt) (by positivity)
    _ = (Real.sqrt (4 * π / 3 * R ^ 3) * ‖q‖ / (1 - Real.sqrt (R / (2 * π)) * ‖q‖)) * C_k := by
        rw [div_eq_mul_inv]; ring

/-- Explicit Eskin–Ralston / Stefanov nonlinear backscattering contraction constant on the
frequency ball `closedBall 0 K` (`k ∈ (0, π K]`):
$$C_{\mathrm{BS}}(R, K, \eta)
  = \frac{4\pi}{3} (R K)^{3/2}\,\frac{\eta(2 - \eta)}{(1 - \eta)^2}.$$ -/
def nonlinearBackscatterContractConst (R K η : ℝ) : ℝ :=
  (4 * π / 3) * Real.sqrt (R ^ 3 * K ^ 3) * (η * (2 - η) / (1 - η) ^ 2)

/-- Helper: for any `q : SupportedL2 X hX` (`X ⊆ closedBall 0 R`), `q` is integrable on `R3` and
its `L²` integral equals `‖q‖ ^ 2`. -/
lemma supportedL2_integrable_and_norm_sq {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (q : SupportedL2 X hX) :
    Integrable ((q : L2R 3) : R3 → ℂ) volume ∧
      ∫ x : R3, ‖((q : L2R 3) : R3 → ℂ) x‖ ^ 2 = ‖q‖ ^ 2 := by
  have hmem2 : MemLp ((q : L2R 3) : R3 → ℂ) 2 volume := Lp.memLp (q : L2R 3)
  have hvol_fin : volume X < ⊤ :=
    lt_of_le_of_lt (measure_mono hXsub)
      (by rw [volume_closedBall_R3 0 hR.le]; exact ENNReal.ofReal_lt_top)
  have : IsFiniteMeasure ((volume : Measure R3).restrict X) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hint_X : IntegrableOn ((q : L2R 3) : R3 → ℂ) X volume :=
    (hmem2.mono_measure Measure.restrict_le_self).integrable one_le_two
  have hint_full : Integrable ((q : L2R 3) : R3 → ℂ) volume := by
    rw [← integrable_indicator_iff hX] at hint_X
    have hproj : spatialProj X hX (q : L2R 3) = (q : L2R 3) :=
      (mem_supportedL2_iff X hX (q : L2R 3)).mp q.2
    have hsupp : ((q : L2R 3) : R3 → ℂ) =ᵐ[volume] X.indicator ((q : L2R 3) : R3 → ℂ) := by
      have h1 := spatialProj_coeFn X hX (q : L2R 3)
      rwa [hproj] at h1
    exact hint_X.congr hsupp.symm
  have hnorm_sq : ∫ x : R3, ‖((q : L2R 3) : R3 → ℂ) x‖ ^ 2 = ‖q‖ ^ 2 := by
    have h1 := L2.inner_def (𝕜 := ℂ) (q : L2R 3) (q : L2R 3)
    have h2 : inner ℂ (q : L2R 3) (q : L2R 3) = ((‖(q : L2R 3)‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp
    have h3 : ∫ x : R3, inner ℂ (((q : L2R 3) : R3 → ℂ) x) (((q : L2R 3) : R3 → ℂ) x) =
        ∫ x : R3, ((‖((q : L2R 3) : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) :=
      integral_congr_ae (Eventually.of_forall fun x => by
        dsimp only; rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp)
    have h4 : ∫ x : R3, ((‖((q : L2R 3) : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) =
        ((∫ x : R3, ‖((q : L2R 3) : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
    rw [h3, h4] at h1
    exact (Complex.ofReal_injective (h2.symm.trans h1)).symm
  exact ⟨hint_full, hnorm_sq⟩

/-- Core frequency-ball triangle inequality for nonlinear 3D backscattering:
for any `q₁, q₂ : SupportedL2 X hX` with `√(R / (2π)) ‖q_j‖ ≤ η < 1` and cutoff `K > 0`,
letting `B_j(ξ) = backscatterToFourier 3 (fun k θ => nonlinearBackscatter3D k θ ... q_j) ξ`,
the `L²(B_K)` norm of `𝓕(q₁ - q₂)` is controlled by the nonlinear backscattering difference plus
`nonlinearBackscatterContractConst R K η * ‖q₁ - q₂‖`! -/
theorem norm_fourier_closedBall_le_nonlinearBackscatter {X : Set R3} (hX : MeasurableSet X)
    {R K η : ℝ} (hR : 0 < R) (hK : 0 < K) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hη_nn : 0 ≤ η) (hη : η < 1) {q₁ q₂ : SupportedL2 X hX}
    (hq₁ : Real.sqrt (R / (2 * π)) * ‖q₁‖ ≤ η) (hq₂ : Real.sqrt (R / (2 * π)) * ‖q₂‖ ≤ η)
    {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (hdata_int : IntegrableOn (fun ξ : R3 =>
      ‖backscatterToFourier 3 (fun k θ => nonlinearBackscatter3D k θ hX hR hXsub q₁) ξ -
        backscatterToFourier 3 (fun k θ => nonlinearBackscatter3D k θ hX hR hXsub q₂) ξ‖ ^ 2)
      (closedBall (0 : R3) K) volume)
    (hdata_bd : ∫ ξ in closedBall (0 : R3) K,
      ‖backscatterToFourier 3 (fun k θ => nonlinearBackscatter3D k θ hX hR hXsub q₁) ξ -
        backscatterToFourier 3 (fun k θ => nonlinearBackscatter3D k θ hX hR hXsub q₂) ξ‖ ^ 2 ≤
      δ ^ 2) :
    Real.sqrt (∫ ξ in closedBall (0 : R3) K,
        ‖𝓕 (((q₁ - q₂ : SupportedL2 X hX) : L2R 3) : R3 → ℂ) ξ‖ ^ 2) ≤
      δ + nonlinearBackscatterContractConst R K η * ‖q₁ - q₂‖ := by
  set B_K : Set R3 := closedBall (0 : R3) K
  set μK : Measure R3 := (volume : Measure R3).restrict B_K
  set dq : SupportedL2 X hX := q₁ - q₂
  set B_nl1 := backscatterToFourier 3 (fun k θ => nonlinearBackscatter3D k θ hX hR hXsub q₁)
  set B_nl2 := backscatterToFourier 3 (fun k θ => nonlinearBackscatter3D k θ hX hR hXsub q₂)
  set c_rem : ℝ := Real.sqrt (4 * π / 3 * R ^ 3) * (η * (2 - η) / (1 - η) ^ 2) * ‖q₁ - q₂‖
  have hc_rem_nn : 0 ≤ c_rem := by
    dsimp only [c_rem]
    have h2 : 0 ≤ 2 - η := by linarith
    positivity
  have hpt : ∀ᵐ ξ : R3 ∂μK,
      ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ≤ ‖B_nl1 ξ - B_nl2 ξ‖ + c_rem := by
    have hne : ∀ᵐ ξ : R3 ∂volume, ξ ≠ 0 :=
      ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_of_ae (s := B_K) hne] with ξ hξ
    have hq1_int := (supportedL2_integrable_and_norm_sq hR hXsub q₁).1
    have hq2_int := (supportedL2_integrable_and_norm_sq hR hXsub q₂).1
    have hF_sub : 𝓕 ((dq : L2R 3) : R3 → ℂ) ξ =
        𝓕 ((q₁ : L2R 3) : R3 → ℂ) ξ - 𝓕 ((q₂ : L2R 3) : R3 → ℂ) ξ := by
      have hsub_ae : ((dq : L2R 3) : R3 → ℂ) =ᵐ[volume]
          fun x => ((q₁ : L2R 3) : R3 → ℂ) x - ((q₂ : L2R 3) : R3 → ℂ) x :=
        Lp.coeFn_sub (q₁ : L2R 3) (q₂ : L2R 3)
      rw [Real.fourier_congr_ae hsub_ae, Real.fourier_eq', Real.fourier_eq', Real.fourier_eq']
      simp only [smul_eq_mul]
      have hphase_c : Continuous (fun x : R3 =>
          Complex.exp (((-2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
      have hi1 : Integrable (fun x : R3 =>
          Complex.exp (((-2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
            ((q₁ : L2R 3) : R3 → ℂ) x) volume :=
        hq1_int.norm.mono' (hphase_c.aestronglyMeasurable.mul hq1_int.aestronglyMeasurable)
          (Eventually.of_forall fun x => by
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
      have hi2 : Integrable (fun x : R3 =>
          Complex.exp (((-2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
            ((q₂ : L2R 3) : R3 → ℂ) x) volume :=
        hq2_int.norm.mono' (hphase_c.aestronglyMeasurable.mul hq2_int.aestronglyMeasurable)
          (Eventually.of_forall fun x => by
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
      simpa only [mul_sub] using integral_sub hi1 hi2
    set k := π * ‖ξ‖
    set θ := -(‖ξ‖⁻¹ • ξ)
    have hF1 := fourier_eq_neg_bornBackscatter 3 ((q₁ : L2R 3) : R3 → ℂ) hξ
    have hF2 := fourier_eq_neg_bornBackscatter 3 ((q₂ : L2R 3) : R3 → ℂ) hξ
    have hnl1 := nonlinearBackscatter3D_eq_born_add_rem k θ hX hR hXsub q₁
    have hnl2 := nonlinearBackscatter3D_eq_born_add_rem k θ hX hR hXsub q₂
    have hB1 : B_nl1 ξ = -nonlinearBackscatter3D k θ hX hR hXsub q₁ := by
      dsimp only [B_nl1, backscatterToFourier, k, θ]; simp only [hξ, ↓reduceIte]
    have hB2 : B_nl2 ξ = -nonlinearBackscatter3D k θ hX hR hXsub q₂ := by
      dsimp only [B_nl2, backscatterToFourier, k, θ]; simp only [hξ, ↓reduceIte]
    have hsplit : 𝓕 ((dq : L2R 3) : R3 → ℂ) ξ =
        (B_nl1 ξ - B_nl2 ξ) +
          (nonlinearBackscatterRem3D k θ hX hR hXsub q₁ -
            nonlinearBackscatterRem3D k θ hX hR hXsub q₂) := by
      rw [hF_sub, hF1, hF2, hB1, hB2, hnl1, hnl2]
      ring
    rw [hsplit]
    exact (norm_add_le _ _).trans
      (add_le_add le_rfl (norm_nonlinearBackscatterRem3D_sub_le k θ hX hR hXsub hη_nn hη hq₁ hq₂))
  -- Square & integrate over `B_K` using Minkowski (`√(∫ (a + c)²) ≤ √(∫ a²) + √(∫ c²)`)!
  have hdq_int := (supportedL2_integrable_and_norm_sq hR hXsub dq).1
  have hF_sq_int : IntegrableOn (fun ξ : R3 => ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2) B_K volume :=
    (memLp_two_fourier hdq_int (Lp.memLp (dq : L2R 3))).norm.integrable_sq.integrableOn
  have : IsFiniteMeasure μK :=
    ⟨by rw [Measure.restrict_apply_univ, volume_closedBall_R3 0 hK.le]; exact ENNReal.ofReal_lt_top⟩
  have hdata_abs_int : Integrable (fun ξ : R3 => ‖B_nl1 ξ - B_nl2 ξ‖) μK := by
    have hm : AEStronglyMeasurable (fun ξ : R3 => ‖B_nl1 ξ - B_nl2 ξ‖) μK := by
      have hsq_m := hdata_int.aestronglyMeasurable
      have h1 : (fun ξ : R3 => ‖B_nl1 ξ - B_nl2 ξ‖) =
          fun ξ : R3 => Real.sqrt (‖B_nl1 ξ - B_nl2 ξ‖ ^ 2) := by
        funext ξ; exact (Real.sqrt_sq (norm_nonneg _)).symm
      rw [h1]
      exact Real.continuous_sqrt.comp_aestronglyMeasurable hsq_m
    refine ((hdata_int.add (integrable_const (1 : ℝ))).mono' hm (Eventually.of_forall fun ξ => ?_))
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (‖B_nl1 ξ - B_nl2 ξ‖ - 1)]
  have hvol_K : (volume B_K).toReal = 4 * π / 3 * K ^ 3 := by
    rw [volume_closedBall_R3 0 hK.le, ENNReal.toReal_ofReal (by positivity)]
  have hCS : ∫ ξ in B_K, ‖B_nl1 ξ - B_nl2 ξ‖ ≤
      Real.sqrt (4 * π / 3 * K ^ 3) * δ := by
    have hsq_le : (∫ ξ in B_K, ‖B_nl1 ξ - B_nl2 ξ‖) ^ 2 ≤
        (4 * π / 3 * K ^ 3) * (∫ ξ in B_K, ‖B_nl1 ξ - B_nl2 ξ‖ ^ 2) := by
      set A := ∫ ξ in B_K, ‖B_nl1 ξ - B_nl2 ξ‖
      set B2 := ∫ ξ in B_K, ‖B_nl1 ξ - B_nl2 ξ‖ ^ 2
      set V := 4 * π / 3 * K ^ 3
      have hV_pos : 0 < V := by dsimp only [V]; positivity
      have hquad : 0 ≤ ∫ ξ in B_K, (‖B_nl1 ξ - B_nl2 ξ‖ - A / V) ^ 2 :=
        integral_nonneg fun _ => sq_nonneg _
      have hexp : ∫ ξ in B_K, (‖B_nl1 ξ - B_nl2 ξ‖ - A / V) ^ 2 =
          B2 - 2 * (A / V) * A + (A / V) ^ 2 * V := by
        have hfun : (fun ξ : R3 => (‖B_nl1 ξ - B_nl2 ξ‖ - A / V) ^ 2) =
            fun ξ : R3 => (‖B_nl1 ξ - B_nl2 ξ‖ ^ 2 - (2 * (A / V)) * ‖B_nl1 ξ - B_nl2 ξ‖) +
              (A / V) ^ 2 := by funext ξ; ring
        have hsub_int : Integrable (fun ξ : R3 =>
            ‖B_nl1 ξ - B_nl2 ξ‖ ^ 2 - (2 * (A / V)) * ‖B_nl1 ξ - B_nl2 ξ‖) μK :=
          hdata_int.sub (hdata_abs_int.const_mul _)
        rw [hfun, integral_add hsub_int (integrable_const _),
          integral_sub hdata_int (hdata_abs_int.const_mul _), integral_const_mul,
          setIntegral_const, smul_eq_mul, Measure.real_def, hvol_K]
        dsimp only [A, B2, V]; ring
      rw [hexp] at hquad
      have hmul := mul_nonneg hV_pos.le hquad
      have hsimp : V * (B2 - 2 * (A / V) * A + (A / V) ^ 2 * V) = V * B2 - A ^ 2 := by
        field_simp [hV_pos.ne']; ring
      linarith
    have hsq_le2 : (∫ ξ in B_K, ‖B_nl1 ξ - B_nl2 ξ‖) ^ 2 ≤
        (Real.sqrt (4 * π / 3 * K ^ 3) * δ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact hsq_le.trans (mul_le_mul_of_nonneg_left hdata_bd (by positivity))
    have hA_nn : 0 ≤ ∫ ξ in B_K, ‖B_nl1 ξ - B_nl2 ξ‖ :=
      integral_nonneg fun _ => norm_nonneg _
    nlinarith [hA_nn, mul_nonneg (Real.sqrt_nonneg (4 * π / 3 * K ^ 3)) hδ_nn]
  have hRHS_sq : ∫ ξ in B_K, ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2 ≤
      (δ + nonlinearBackscatterContractConst R K η * ‖q₁ - q₂‖) ^ 2 := by
    have hpt_sq : ∀ᵐ ξ : R3 ∂μK,
        ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2 ≤
        ‖B_nl1 ξ - B_nl2 ξ‖ ^ 2 + (2 * c_rem) * ‖B_nl1 ξ - B_nl2 ξ‖ + c_rem ^ 2 := by
      filter_upwards [hpt] with ξ hξ
      have h1 : ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2 ≤ (‖B_nl1 ξ - B_nl2 ξ‖ + c_rem) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hξ 2
      linarith [show (‖B_nl1 ξ - B_nl2 ξ‖ + c_rem) ^ 2 =
        ‖B_nl1 ξ - B_nl2 ξ‖ ^ 2 + (2 * c_rem) * ‖B_nl1 ξ - B_nl2 ξ‖ + c_rem ^ 2 by ring]
    have hdom1_int : Integrable (fun ξ : R3 =>
        ‖B_nl1 ξ - B_nl2 ξ‖ ^ 2 + (2 * c_rem) * ‖B_nl1 ξ - B_nl2 ξ‖) μK :=
      hdata_int.add (hdata_abs_int.const_mul (2 * c_rem))
    have hdom_int : Integrable
        (fun ξ : R3 => ‖B_nl1 ξ - B_nl2 ξ‖ ^ 2 + (2 * c_rem) * ‖B_nl1 ξ - B_nl2 ξ‖ + c_rem ^ 2)
        μK :=
      hdom1_int.add (integrable_const _)
    have hc_prod : Real.sqrt (4 * π / 3 * K ^ 3) * c_rem =
        nonlinearBackscatterContractConst R K η * ‖q₁ - q₂‖ := by
      dsimp only [c_rem, nonlinearBackscatterContractConst]
      have hsq : Real.sqrt (4 * π / 3 * K ^ 3) * Real.sqrt (4 * π / 3 * R ^ 3) =
          (4 * π / 3) * Real.sqrt (R ^ 3 * K ^ 3) := by
        rw [← Real.sqrt_mul (by positivity)]
        have hmul : (4 * π / 3 * K ^ 3) * (4 * π / 3 * R ^ 3) =
            (4 * π / 3) ^ 2 * (R ^ 3 * K ^ 3) := by ring
        rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      calc Real.sqrt (4 * π / 3 * K ^ 3) *
            (Real.sqrt (4 * π / 3 * R ^ 3) * (η * (2 - η) / (1 - η) ^ 2) * ‖q₁ - q₂‖)
          = (Real.sqrt (4 * π / 3 * K ^ 3) * Real.sqrt (4 * π / 3 * R ^ 3)) *
              (η * (2 - η) / (1 - η) ^ 2) * ‖q₁ - q₂‖ := by ring
        _ = (4 * π / 3) * Real.sqrt (R ^ 3 * K ^ 3) * (η * (2 - η) / (1 - η) ^ 2) * ‖q₁ - q₂‖ := by
            rw [hsq]
    calc ∫ ξ in B_K, ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2
        ≤ ∫ ξ in B_K, (‖B_nl1 ξ - B_nl2 ξ‖ ^ 2 + (2 * c_rem) * ‖B_nl1 ξ - B_nl2 ξ‖ + c_rem ^ 2) :=
          integral_mono_ae hF_sq_int hdom_int hpt_sq
      _ = (∫ ξ in B_K, ‖B_nl1 ξ - B_nl2 ξ‖ ^ 2) +
            (2 * c_rem) * (∫ ξ in B_K, ‖B_nl1 ξ - B_nl2 ξ‖) +
            (4 * π / 3 * K ^ 3) * c_rem ^ 2 := by
          rw [integral_add hdom1_int (integrable_const _),
            integral_add hdata_int (hdata_abs_int.const_mul _), integral_const_mul,
            setIntegral_const, smul_eq_mul, Measure.real_def, hvol_K]
      _ ≤ δ ^ 2 + (2 * c_rem) * (Real.sqrt (4 * π / 3 * K ^ 3) * δ) +
            (4 * π / 3 * K ^ 3) * c_rem ^ 2 := by
          gcongr
      _ = (δ + Real.sqrt (4 * π / 3 * K ^ 3) * c_rem) ^ 2 := by
          have hsq : Real.sqrt (4 * π / 3 * K ^ 3) ^ 2 = 4 * π / 3 * K ^ 3 :=
            Real.sq_sqrt (by positivity)
          rw [add_sq, mul_pow (Real.sqrt (4 * π / 3 * K ^ 3)) c_rem, hsq]; ring
      _ = (δ + nonlinearBackscatterContractConst R K η * ‖q₁ - q₂‖) ^ 2 := by rw [hc_prod]
  have hRHS_nn : 0 ≤ δ + nonlinearBackscatterContractConst R K η * ‖q₁ - q₂‖ := by
    dsimp only [nonlinearBackscatterContractConst]
    have h2 : 0 ≤ 2 - η := by linarith
    positivity
  calc Real.sqrt (∫ ξ in B_K, ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2)
      ≤ Real.sqrt ((δ + nonlinearBackscatterContractConst R K η * ‖q₁ - q₂‖) ^ 2) :=
        Real.sqrt_le_sqrt hRHS_sq
    _ = δ + nonlinearBackscatterContractConst R K η * ‖q₁ - q₂‖ := Real.sqrt_sq hRHS_nn

/-- **Eskin–Ralston / Stefanov Small-Potential Nonlinear 3D Backscattering Lipschitz Stability:**
for any measurable scatterer `X ⊆ closedBall 0 R`, frequency cutoff `K > 0`, spectral visibility
tail `θ_vis ∈ [0, 1)`, and potential smallness `η < 1` satisfying the explicit contraction
condition `nonlinearBackscatterContractConst R K η < √(1 - θ_vis²)`, any two potentials
`q₁, q₂ ∈ SupportedL2 X hX` with `√(R / (2π)) ‖q_j‖ ≤ η` whose difference has high-frequency tail
`∫_{‖ξ‖ > K} ‖𝓕(q₁ - q₂) ξ‖² ≤ θ_vis² ‖q₁ - q₂‖²` satisfy the explicit Lipschitz stability bound:
$$\|q_1 - q_2\|_{L^2} \le
  \frac{1}{\sqrt{1 - \theta_{\mathrm{vis}}^2} - C_{\mathrm{BS}}(R, K, \eta)}\,\delta.$$ -/
theorem nonlinearBackscatter3D_visible_lipschitz_stability {X : Set R3} (hX : MeasurableSet X)
    {R K η θ_vis δ : ℝ} (hR : 0 < R) (hK : 0 < K) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hη_nn : 0 ≤ η) (hη : η < 1) (hθ_nn : 0 ≤ θ_vis) (hθ_lt : θ_vis < 1) (hδ_nn : 0 ≤ δ)
    (hcontract : nonlinearBackscatterContractConst R K η < Real.sqrt (1 - θ_vis ^ 2))
    {q₁ q₂ : SupportedL2 X hX}
    (hq₁ : Real.sqrt (R / (2 * π)) * ‖q₁‖ ≤ η) (hq₂ : Real.sqrt (R / (2 * π)) * ‖q₂‖ ≤ η)
    (htail : ∫ ξ in (closedBall (0 : R3) K)ᶜ,
        ‖𝓕 (((q₁ - q₂ : SupportedL2 X hX) : L2R 3) : R3 → ℂ) ξ‖ ^ 2 ≤
      θ_vis ^ 2 * ‖q₁ - q₂‖ ^ 2)
    (hdata_int : IntegrableOn (fun ξ : R3 =>
      ‖backscatterToFourier 3 (fun k θ => nonlinearBackscatter3D k θ hX hR hXsub q₁) ξ -
        backscatterToFourier 3 (fun k θ => nonlinearBackscatter3D k θ hX hR hXsub q₂) ξ‖ ^ 2)
      (closedBall (0 : R3) K) volume)
    (hdata_bd : ∫ ξ in closedBall (0 : R3) K,
      ‖backscatterToFourier 3 (fun k θ => nonlinearBackscatter3D k θ hX hR hXsub q₁) ξ -
        backscatterToFourier 3 (fun k θ => nonlinearBackscatter3D k θ hX hR hXsub q₂) ξ‖ ^ 2 ≤
      δ ^ 2) :
    ‖q₁ - q₂‖ ≤
      δ / (Real.sqrt (1 - θ_vis ^ 2) - nonlinearBackscatterContractConst R K η) := by
  set dq : SupportedL2 X hX := q₁ - q₂
  have ⟨hdq1, hdq_sq⟩ := supportedL2_integrable_and_norm_sq hR hXsub dq
  have hF_int : Integrable (fun ξ : R3 => ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2) volume :=
    (memLp_two_fourier hdq1 (Lp.memLp (dq : L2R 3))).norm.integrable_sq
  have hsplit : ‖dq‖ ^ 2 =
      (∫ ξ in closedBall (0 : R3) K, ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2) +
      (∫ ξ in (closedBall (0 : R3) K)ᶜ, ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2) := by
    rw [← hdq_sq, ← integral_norm_sq_fourier_eq hdq1 (Lp.memLp (dq : L2R 3)),
      integral_add_compl isClosed_closedBall.measurableSet hF_int]
  have hlow_sq : (1 - θ_vis ^ 2) * ‖dq‖ ^ 2 ≤
      ∫ ξ in closedBall (0 : R3) K, ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2 := by
    linarith
  have h1mθ_nn : 0 ≤ 1 - θ_vis ^ 2 := by nlinarith
  have hlow : Real.sqrt (1 - θ_vis ^ 2) * ‖dq‖ ≤
      Real.sqrt (∫ ξ in closedBall (0 : R3) K, ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2) := by
    calc Real.sqrt (1 - θ_vis ^ 2) * ‖dq‖
        = Real.sqrt ((1 - θ_vis ^ 2) * ‖dq‖ ^ 2) := by
          rw [Real.sqrt_mul h1mθ_nn, Real.sqrt_sq (norm_nonneg dq)]
      _ ≤ Real.sqrt (∫ ξ in closedBall (0 : R3) K, ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2) :=
          Real.sqrt_le_sqrt hlow_sq
  have hup := norm_fourier_closedBall_le_nonlinearBackscatter hX hR hK hXsub hη_nn hη hq₁ hq₂
    hδ_nn hdata_int hdata_bd
  have hmargin : 0 < Real.sqrt (1 - θ_vis ^ 2) - nonlinearBackscatterContractConst R K η := by
    linarith
  have hmul : (Real.sqrt (1 - θ_vis ^ 2) - nonlinearBackscatterContractConst R K η) * ‖dq‖ ≤ δ := by
    linarith
  exact (le_div_iff₀' hmargin).mpr hmul

/-- **Small-Potential Nonlinear 3D Backscattering Uniqueness (Eskin–Ralston / Stefanov):**
if two small potentials `q₁, q₂ ∈ SupportedL2 X hX` satisfy the contraction bound and have
identical nonlinear 3D backscattering data on `k ∈ (0, π K]`, `θ ∈ S²`, then `q₁ = q₂`! -/
theorem nonlinearBackscatter3D_visible_uniqueness {X : Set R3} (hX : MeasurableSet X)
    {R K η θ_vis : ℝ} (hR : 0 < R) (hK : 0 < K) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hη_nn : 0 ≤ η) (hη : η < 1) (hθ_nn : 0 ≤ θ_vis) (hθ_lt : θ_vis < 1)
    (hcontract : nonlinearBackscatterContractConst R K η < Real.sqrt (1 - θ_vis ^ 2))
    {q₁ q₂ : SupportedL2 X hX}
    (hq₁ : Real.sqrt (R / (2 * π)) * ‖q₁‖ ≤ η) (hq₂ : Real.sqrt (R / (2 * π)) * ‖q₂‖ ≤ η)
    (htail : ∫ ξ in (closedBall (0 : R3) K)ᶜ,
        ‖𝓕 (((q₁ - q₂ : SupportedL2 X hX) : L2R 3) : R3 → ℂ) ξ‖ ^ 2 ≤
      θ_vis ^ 2 * ‖q₁ - q₂‖ ^ 2)
    (heq : ∀ (k : ℝ) (θ : R3), 0 < k → k ≤ π * K → ‖θ‖ = 1 →
      nonlinearBackscatter3D k θ hX hR hXsub q₁ = nonlinearBackscatter3D k θ hX hR hXsub q₂) :
    q₁ = q₂ := by
  have hpt0 : ∀ ξ ∈ closedBall (0 : R3) K,
      backscatterToFourier 3 (fun k θ => nonlinearBackscatter3D k θ hX hR hXsub q₁) ξ -
        backscatterToFourier 3 (fun k θ => nonlinearBackscatter3D k θ hX hR hXsub q₂) ξ = 0 := by
    intro ξ hξ
    rw [mem_closedBall, dist_zero_right] at hξ
    unfold backscatterToFourier
    split_ifs with h0
    · simp
    · have hk_pos : 0 < π * ‖ξ‖ := mul_pos Real.pi_pos (norm_pos_iff.mpr h0)
      have hk_le : π * ‖ξ‖ ≤ π * K := mul_le_mul_of_nonneg_left hξ Real.pi_pos.le
      have hθ : ‖-(‖ξ‖⁻¹ • ξ)‖ = 1 := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
      dsimp only
      rw [heq (π * ‖ξ‖) (-(‖ξ‖⁻¹ • ξ)) hk_pos hk_le hθ, sub_self]
  have hzero_fun : (fun ξ : R3 =>
      ‖backscatterToFourier 3 (fun k θ => nonlinearBackscatter3D k θ hX hR hXsub q₁) ξ -
        backscatterToFourier 3 (fun k θ => nonlinearBackscatter3D k θ hX hR hXsub q₂) ξ‖ ^ 2)
      =ᵐ[volume.restrict (closedBall (0 : R3) K)] 0 := by
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with ξ hξ
    rw [hpt0 ξ hξ, norm_zero, zero_pow two_ne_zero]; rfl
  have hdata_int : IntegrableOn (fun ξ : R3 =>
      ‖backscatterToFourier 3 (fun k θ => nonlinearBackscatter3D k θ hX hR hXsub q₁) ξ -
        backscatterToFourier 3 (fun k θ => nonlinearBackscatter3D k θ hX hR hXsub q₂) ξ‖ ^ 2)
      (closedBall (0 : R3) K) volume :=
    (integrable_zero _ _ _).congr hzero_fun.symm
  have hdata_bd : ∫ ξ in closedBall (0 : R3) K,
      ‖backscatterToFourier 3 (fun k θ => nonlinearBackscatter3D k θ hX hR hXsub q₁) ξ -
        backscatterToFourier 3 (fun k θ => nonlinearBackscatter3D k θ hX hR hXsub q₂) ξ‖ ^ 2 ≤
      (0 : ℝ) ^ 2 := by
    rw [integral_congr_ae hzero_fun]
    simp only [Pi.zero_apply, integral_zero]
    norm_num
  have hstab := nonlinearBackscatter3D_visible_lipschitz_stability hX hR hK hXsub hη_nn hη
    hθ_nn hθ_lt le_rfl hcontract hq₁ hq₂ htail hdata_int hdata_bd
  rw [zero_div] at hstab
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hstab (norm_nonneg _)))

/-- **Unconditional Small-Potential Nonlinear 3D Backscattering Sobolev Stability** (zero
visibility hypothesis): for ANY two potentials `q₁, q₂ ∈ SupportedL2 X hX` with
`√(R / (2π)) ‖q_j‖ ≤ η < 1`, $\dot{H}^s$ bound
`∫ ‖ξ‖^{2s} ‖𝓕(q₁ - q₂) ξ‖² ≤ S²` (`s > 0`, `S ≥ 0`), and cutoff `K > 0` with
`nonlinearBackscatterContractConst R K η < 1`:
$$\|q_1 - q_2\|_{L^2} \le
  \frac{\delta + K^{-s} S}{1 - C_{\mathrm{BS}}(R, K, \eta)}.$$ -/
theorem nonlinearBackscatter3D_sobolev_stability {X : Set R3} (hX : MeasurableSet X)
    {R K η s S δ : ℝ} (hR : 0 < R) (hK : 0 < K) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hη_nn : 0 ≤ η) (hη : η < 1) (hs : 0 < s) (hS : 0 ≤ S) (hδ_nn : 0 ≤ δ)
    (hcontract : nonlinearBackscatterContractConst R K η < 1)
    {q₁ q₂ : SupportedL2 X hX}
    (hq₁ : Real.sqrt (R / (2 * π)) * ‖q₁‖ ≤ η) (hq₂ : Real.sqrt (R / (2 * π)) * ‖q₂‖ ≤ η)
    (hsob_int : Integrable (fun ξ : R3 =>
      ‖ξ‖ ^ (2 * s) * ‖𝓕 (((q₁ - q₂ : SupportedL2 X hX) : L2R 3) : R3 → ℂ) ξ‖ ^ 2))
    (hsob : ∫ ξ : R3,
      ‖ξ‖ ^ (2 * s) * ‖𝓕 (((q₁ - q₂ : SupportedL2 X hX) : L2R 3) : R3 → ℂ) ξ‖ ^ 2 ≤ S ^ 2)
    (hdata_int : IntegrableOn (fun ξ : R3 =>
      ‖backscatterToFourier 3 (fun k θ => nonlinearBackscatter3D k θ hX hR hXsub q₁) ξ -
        backscatterToFourier 3 (fun k θ => nonlinearBackscatter3D k θ hX hR hXsub q₂) ξ‖ ^ 2)
      (closedBall (0 : R3) K) volume)
    (hdata_bd : ∫ ξ in closedBall (0 : R3) K,
      ‖backscatterToFourier 3 (fun k θ => nonlinearBackscatter3D k θ hX hR hXsub q₁) ξ -
        backscatterToFourier 3 (fun k θ => nonlinearBackscatter3D k θ hX hR hXsub q₂) ξ‖ ^ 2 ≤
      δ ^ 2) :
    ‖q₁ - q₂‖ ≤
      (δ + K ^ (-s) * S) / (1 - nonlinearBackscatterContractConst R K η) := by
  set dq : SupportedL2 X hX := q₁ - q₂
  have ⟨hdq1, hdq_sq⟩ := supportedL2_integrable_and_norm_sq hR hXsub dq
  have hF_int : Integrable (fun ξ : R3 => ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2) volume :=
    (memLp_two_fourier hdq1 (Lp.memLp (dq : L2R 3))).norm.integrable_sq
  have hsplit : ‖dq‖ ^ 2 =
      (∫ ξ in closedBall (0 : R3) K, ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2) +
      (∫ ξ in (closedBall (0 : R3) K)ᶜ, ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2) := by
    rw [← hdq_sq, ← integral_norm_sq_fourier_eq hdq1 (Lp.memLp (dq : L2R 3)),
      integral_add_compl isClosed_closedBall.measurableSet hF_int]
  have htail : ∫ ξ in (closedBall (0 : R3) K)ᶜ, ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2 ≤
      (K ^ (-s) * S) ^ 2 := by
    have hpt : ∀ ξ ∈ (closedBall (0 : R3) K)ᶜ,
        ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2 ≤
        K ^ (-(2 * s)) * (‖ξ‖ ^ (2 * s) * ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2) := by
      intro ξ hξ
      rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hξ
      have hpow_le : K ^ (2 * s) ≤ ‖ξ‖ ^ (2 * s) :=
        Real.rpow_le_rpow hK.le hξ.le (by positivity)
      have hinv : K ^ (-(2 * s)) * K ^ (2 * s) = 1 := by
        rw [← Real.rpow_add hK, neg_add_cancel, Real.rpow_zero]
      have h1 : 1 ≤ K ^ (-(2 * s)) * ‖ξ‖ ^ (2 * s) := by
        calc (1 : ℝ) = K ^ (-(2 * s)) * K ^ (2 * s) := hinv.symm
          _ ≤ K ^ (-(2 * s)) * ‖ξ‖ ^ (2 * s) :=
              mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hK.le _)
      calc ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2 = 1 * ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2 :=
            (one_mul _).symm
        _ ≤ (K ^ (-(2 * s)) * ‖ξ‖ ^ (2 * s)) * ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = K ^ (-(2 * s)) * (‖ξ‖ ^ (2 * s) * ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2) := by ring
    have hsq_K : K ^ (-(2 * s)) * S ^ 2 = (K ^ (-s) * S) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (K ^ (-s)) 2, ← Real.rpow_mul hK.le]
      congr 2; push_cast; ring
    rw [← hsq_K]
    calc ∫ ξ in (closedBall (0 : R3) K)ᶜ, ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2
        ≤ ∫ ξ in (closedBall (0 : R3) K)ᶜ,
            K ^ (-(2 * s)) * (‖ξ‖ ^ (2 * s) * ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2) :=
          setIntegral_mono_on hF_int.integrableOn (hsob_int.const_mul _).integrableOn
            isClosed_closedBall.measurableSet.compl hpt
      _ = K ^ (-(2 * s)) *
            ∫ ξ in (closedBall (0 : R3) K)ᶜ,
              ‖ξ‖ ^ (2 * s) * ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2 := integral_const_mul _ _
      _ ≤ K ^ (-(2 * s)) *
            ∫ ξ : R3, ‖ξ‖ ^ (2 * s) * ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hsob_int
              (Eventually.of_forall fun ξ =>
                mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)))
            (Real.rpow_nonneg hK.le _)
      _ ≤ K ^ (-(2 * s)) * S ^ 2 := mul_le_mul_of_nonneg_left hsob (Real.rpow_nonneg hK.le _)
  have hup := norm_fourier_closedBall_le_nonlinearBackscatter hX hR hK hXsub hη_nn hη hq₁ hq₂
    hδ_nn hdata_int hdata_bd
  have htri : ‖dq‖ ≤
      Real.sqrt (∫ ξ in closedBall (0 : R3) K, ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2) +
      K ^ (-s) * S := by
    have ha_nn : 0 ≤ Real.sqrt (∫ ξ in closedBall (0 : R3) K, ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2) :=
      Real.sqrt_nonneg _
    have hb_nn : 0 ≤ K ^ (-s) * S := mul_nonneg (Real.rpow_nonneg hK.le _) hS
    have hsq_le : ‖dq‖ ^ 2 ≤
        (Real.sqrt (∫ ξ in closedBall (0 : R3) K, ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2) +
          K ^ (-s) * S) ^ 2 := by
      rw [hsplit]
      have hsq_a : Real.sqrt (∫ ξ in closedBall (0 : R3) K,
          ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2) ^ 2 =
          ∫ ξ in closedBall (0 : R3) K, ‖𝓕 ((dq : L2R 3) : R3 → ℂ) ξ‖ ^ 2 :=
        Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
      nlinarith
    nlinarith [norm_nonneg dq]
  have hmargin : 0 < 1 - nonlinearBackscatterContractConst R K η := by linarith
  have hmul : (1 - nonlinearBackscatterContractConst R K η) * ‖dq‖ ≤ δ + K ^ (-s) * S := by
    linarith
  exact (le_div_iff₀' hmargin).mpr hmul

end HighFreqAndNonlinearUniqueness

/-! ## Section 5: Unified Backscattering Uniqueness & Stability Capstone -/

section Capstone

/-- **Unified Backscattering Uniqueness & Stability Capstone:**
bundles all five pillars of the inverse backscattering problem for `(-Δ + q) u = k² u`:
1. Exact multi-frequency Born closed-form inversion & isometric `L²` stability (`∀ d ≥ 1`).
2. Limited-band, limited-aperture Born backscattering uniqueness (`∀ d ≥ 1`).
3. 3D single-direction radial Born closed-form inversion & exact `L²` isometry (`π² / 4`).
4. 3D nonlinear Schrödinger Lippmann–Schwinger uniform-in-frequency solvability, convergent Born
   series, rotational covariance (angle-independent radial backscattering), and `O(1 / |k|)`
   high-frequency nonlinear-to-Born asymptotics for `C¹` potentials.
5. Eskin–Ralston / Stefanov small-potential nonlinear 3D backscattering uniqueness, Lipschitz
   stability, and unconditional Sobolev high-frequency stability. -/
theorem backscattering_uniqueness_capstone :
    (∀ (d : ℕ), 1 ≤ d → ∀ (q : Rd d → ℂ), Continuous q → Integrable q volume →
      Integrable (𝓕 q) volume → ∀ x : Rd d, bornBackscatterRecon d (bornBackscatter d q) x = q x) ∧
    (∀ (d : ℕ) (R k₀ k₁ : ℝ), 0 ≤ R → 0 < k₀ → k₀ < k₁ →
      ∀ (U : Set (Rd d)), IsOpen U → ∀ (θ₀ : Rd d), θ₀ ∈ U → ‖θ₀‖ = 1 →
      ∀ (q : Rd d → ℂ), Integrable q volume →
      q =ᵐ[volume.restrict (closedBall (0 : Rd d) R)ᶜ] 0 →
      (∀ (k : ℝ) (θ : Rd d), k ∈ Ioo k₀ k₁ → θ ∈ U → ‖θ‖ = 1 → bornBackscatter d q k θ = 0) →
      q =ᵐ[volume] 0) ∧
    (∀ (q : R3 → ℂ) (q₀ : ℝ → ℂ), (∀ x : R3, q x = q₀ ‖x‖) →
      Integrable q volume → MemLp q 2 volume → ∀ (θ₀ : R3), ‖θ₀‖ = 1 →
      ∫ k in Ioi (0 : ℝ), k ^ 2 * ‖bornBackscatter 3 q k θ₀‖ ^ 2 =
        (π ^ 2 / 4) * ∫ x : R3, ‖q x‖ ^ 2) ∧
    (∀ (R M₀ M₁ : ℝ) (hR : 0 < R), 0 ≤ M₀ → 0 ≤ M₁ →
      ∀ (q : SupportedL2 (closedBall (0 : R3) R) isClosed_closedBall.measurableSet),
      Real.sqrt (R / (2 * π)) * ‖q‖ < 1 →
      ∀ (q_fun : R3 → ℂ), ((q : L2R 3) : R3 → ℂ) =ᵐ[volume] q_fun →
      ContDiff ℝ 1 q_fun → (∀ x : R3, R < ‖x‖ → q_fun x = 0) →
      (∀ x : R3, ‖q_fun x‖ ≤ M₀) → (∀ x : R3, ‖fderiv ℝ q_fun x‖ ≤ M₁) →
      ∀ (θ : R3), ‖θ‖ = 1 → ∀ (k : ℝ), k ≠ 0 →
      ‖nonlinearBackscatterRem3D k θ isClosed_closedBall.measurableSet hR Subset.rfl q‖ ≤
        (Real.sqrt (4 * π / 3 * R ^ 3) * ‖q‖ / (1 - Real.sqrt (R / (2 * π)) * ‖q‖)) *
          ((2 * R * M₀ + π * R ^ 2 * M₁) / |k|)) ∧
    (∀ (X : Set R3) (hX : MeasurableSet X) (R K η θ_vis : ℝ) (hR : 0 < R), 0 < K →
      ∀ (hXsub : X ⊆ closedBall (0 : R3) R), 0 ≤ η → η < 1 → 0 ≤ θ_vis → θ_vis < 1 →
      nonlinearBackscatterContractConst R K η < Real.sqrt (1 - θ_vis ^ 2) →
      ∀ (q₁ q₂ : SupportedL2 X hX),
      Real.sqrt (R / (2 * π)) * ‖q₁‖ ≤ η → Real.sqrt (R / (2 * π)) * ‖q₂‖ ≤ η →
      (∫ ξ in (closedBall (0 : R3) K)ᶜ,
        ‖𝓕 (((q₁ - q₂ : SupportedL2 X hX) : L2R 3) : R3 → ℂ) ξ‖ ^ 2 ≤
        θ_vis ^ 2 * ‖q₁ - q₂‖ ^ 2) →
      (∀ (k : ℝ) (θ : R3), 0 < k → k ≤ π * K → ‖θ‖ = 1 →
        nonlinearBackscatter3D k θ hX hR hXsub q₁ = nonlinearBackscatter3D k θ hX hR hXsub q₂) →
      q₁ = q₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d hd q hc hi hF x
    exact bornBackscatter_exact_inversion d hd hc hi hF x
  · intro d R k₀ k₁ hR hk₀ hk₀₁ U hU θ₀ hθ₀ hθ₀u q hi hs hz
    exact bornBackscatter_limited_band_aperture_uniqueness d hR hk₀ hk₀₁ hU hθ₀ hθ₀u hi hs hz
  · intro q q₀ hrad h1 h2 θ₀ hθ₀
    exact radial_bornBackscatter_L2_isometry_single_dir hrad h1 h2 hθ₀
  · intro R M₀ M₁ hR hM₀ hM₁ q hq q_fun hae hc1 hsupp hbd hgr θ hθ k hk
    exact norm_nonlinearBackscatterRem3D_le_inv_k hR hM₀ hM₁ q hq hae hc1 hsupp hbd hgr hθ hk
  · intro X hX R K η θ_vis hR hK hXsub hη_nn hη hθ_nn hθ_lt hcon q₁ q₂ hq₁ hq₂ htail heq
    exact nonlinearBackscatter3D_visible_uniqueness hX hR hK hXsub hη_nn hη hθ_nn hθ_lt hcon
      hq₁ hq₂ htail heq

end Capstone

end MathlibExt.Analysis.Scattering.BackscatteringUniqueness
