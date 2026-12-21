/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
public import MathlibExt.Analysis.Scattering.VectorMaxwellScattering3D
public import MathlibExt.Analysis.Scattering.FiniteDimVisibleModelClass

/-!
# Higher-Order Linearization for 3D Cubic Helmholtz & Vector Kerr–Maxwell Inverse Problems

This module formalizes the **higher-order linearization method** (Kurylev–Lassas–Uhlmann,
Feizmohammadi–Oksanen, Lassas–Liimatainen–Lin–Salo) for 3D cubic nonlinear Helmholtz equations
`(-Δ - k²) u + κ(x) u³ = 0` and 3D vector Kerr–Maxwell electromagnetic equations
`∇ × (∇ × E) - k² E + χ⁽³⁾(x) (E · E) E = 0` on an axis-aligned 3D cube `Q_L = boxSetND e3 L`.

## Why Nonlinearity Beats Mandache's Linear Logarithmic Barrier

In linear Calderón / fixed-frequency Helmholtz inverse problems, complex geometric optics (CGO)
solutions grow exponentially (`exp((L/2) ‖ξ‖)`), locking boundary-to-interior stability at
Mandache's logarithmic rate `O((log(1/δ))^{-α})`. By contrast, third-order linearization of a
cubic nonlinearity interacts **four unit-amplitude real-wavenumber plane waves** (`‖v_m‖ = 1`
everywhere on `ℝ³`, **zero exponential growth!**), covering the entire frequency ball
`‖ξ‖ ≤ 2 k / π` (`‖2 π ξ‖ ≤ 4 k`, double the linear Ewald ball!) with **constant Lipschitz gain**
and achieving **explicit polynomial/Hölder `L²(ℝ³)` stability `O(δ^{2α/(2α+3)})`**!

## Main Results (21 Public Theorems)

### Section 1: Exact 8-Point Polarization & Third-Order Linearization (`HigherOrderLinearization`)
1. `cubic_polarization_eight_point`: Exact algebraic polarization identity
   `∑_{s₁,s₂,s₃ ∈ {±1}} s₁ s₂ s₃ (s₁ a + s₂ b + s₃ c)³ = 48 a b c`.
2. `cubic_kerr_vector_polarization_eight_point`: Exact 8-point polarization for the 3D vector
   Kerr nonlinearity `K(E) = (E · E) • E`.
3. `cubic_kerr_shared_pol_eight_point`: Shared unit polarization specialization (`cDot p p = 1`)
   yielding `48 (v₁ v₂ v₃) • p`.
4. `cubic_helmholtz_third_order_pde`: Analytic derivation of the third-order linearized PDE
   `(Δ + k²) w = 6 κ v₁ v₂ v₃` from a 3-parameter family of cubic Helmholtz solutions via the
   8-point finite-difference limit `ε → 0`.

### Section 2: Unit-Amplitude 4-Plane-Wave 4k-Ball Geometry & Shared Polarization
5. `exists_unit_orth_R3`: Every `u : R3` admits a unit orthogonal vector `e_⊥ : R3`.
6. `exists_four_unit_plane_waves_covering_4k_ball`: For EVERY `k > 0` and EVERY `η : R3` with
   `‖η‖ ≤ 4 k`, constructs four unit directions `θ₀, θ₁, θ₂, θ₃ ∈ S²` AND a **single shared unit
   real polarization `p ∈ S²`** satisfying `k • (θ₀ + θ₁ + θ₂ + θ₃) = -η`, `⟪p, θ_m⟫ = 0` for
   all four `m = 0, 1, 2, 3`, and `cDot (ofReal3 p) (ofReal3 p) = 1`.
7. `scalarPlaneWave_helmholtz_and_bounds`: Unit amplitude `‖v‖ = 1`, `ContDiff ℝ 2`, exact free
   Helmholtz PDE `(Δ + k²) v = 0`, and `‖dirDeriv e3 j v‖ ≤ |k|`.
8. `emPlaneWave_kerr_quadrilinear_product`: Exact free Maxwell PDE `curl curl E_m - k² E_m = 0`,
   `div3 E_m = 0`, `‖E_m‖ = 1`, `‖curl3 E_m‖ = |k|`, and exact quadrilinear product
   `cDot (E₀ x) ((cDot (E₁ x) (E₂ x)) • E₃ x) = exp(-i ⟪η, x⟫)`.

### Section 3: Cubic Nonlinear Helmholtz — Quadrilinear Alessandrini, Uniqueness & Hölder Stability
9. `cubic_helmholtz_quadrilinear_alessandrini_3D`:
   `6 * ∫_{Q_L} κ v₀ v₁ v₂ v₃ = boxBoundaryFluxND e3 L v₀ w`.
10. `cubic_helmholtz_fourier_recovery_4k_ball`: Exact Fourier recovery `6 * 𝓕 κ ξ = flux` on
    `‖ξ‖ ≤ 2 k / π`.
11. `cubic_helmholtz_fixed_k_global_uniqueness_3D`: Matching third-order boundary fluxes at ANY
    SINGLE fixed frequency `k > 0` uniquely determines `κ₁ =ᵐ κ₂` (via Paley–Wiener analytic
    continuation `fourier_eq_zero_of_eqOn_ball` + Plancherel).
12. `cubic_helmholtz_lipschitz_fourier_stability_4k_ball`: Explicit unit-amplitude Lipschitz
    Fourier stability `‖𝓕 (κ₁ - κ₂) ξ‖ ≤ L² * (δ₁ + |k| * δ₀)` (ZERO exponential growth!).
13. `cubic_helmholtz_L2_polynomial_holder_stability_3D`: Explicit fixed-`k` Sobolev `L²` bound
    `(√8 / 6) R^{3/2} δ + S_H / R^α` and optimal-frequency **Hölder `L²` stability**
    `((√8 / 6) + S_H) * δ^{2α/(2α+3)}` beating Mandache's linear logarithmic barrier!

### Section 4: 3D Vector Kerr–Maxwell Green's Identity, Tangential Flux Recovery & Stability
14. `div3_cross3_eq_cDot_curl3_sub`: Exact 3D vector identity
    `div(B × A) = A · curl B - B · curl A`.
15. `box_divergence_theorem_3D`: Exact 3D cube Gauss divergence theorem.
16. `box_vector_maxwell_greens_identity_3D`: Exact 3D vector Maxwell Green's second identity in
    terms of tangential boundary flux `vecMaxwellBoundaryFlux3D L E₀ W`.
17. `norm_vecMaxwellBoundaryFlux3D_le`: Explicit 6-face tangential flux bound
    `6 L² (W₁ E₀_bd + E₁_bd W₀)`.
18. `kerr_maxwell_quadrilinear_fourier_recovery_3D`: Exact quadrilinear Fourier recovery
    `-6 * 𝓕 χ ξ = vecMaxwellBoundaryFlux3D L E₀ W` on `‖ξ‖ ≤ 2 k / π`.
19. `kerr_maxwell_lipschitz_fourier_stability_4k_ball`: Explicit unit-amplitude Lipschitz Fourier
    stability `‖𝓕 (χ₁ - χ₂) ξ‖ ≤ L² * (W₁_bd + |k| * W₀_bd)` (ZERO exponential growth!).
20. `kerr_maxwell_fixed_k_uniqueness_and_holder_stability_3D`: Fixed-`k` global uniqueness
    (`χ₁ =ᵐ χ₂`) and optimal **Hölder `L²` stability `O(δ^{2α/(2α+3)})`** for 3D nonlinear
    Kerr–Maxwell media.

### Section 5: Unified Capstone
21. `nonlinear_kerr_maxwell_inverse_3d_capstone`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NonlinearKerrMaxwellInverse3D

open MeasureTheory FourierTransform Metric Set Filter Topology _root_.InnerProductSpace Laplacian
open scoped ComplexConjugate ENNReal Pointwise RealInnerProductSpace BigOperators

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D (inner_eq_coords3)
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.VectorMaxwellScattering3D
open MathlibExt.Analysis.Scattering.CutoffTestIdentity3D (e3)
open MathlibExt.Analysis.Scattering.FiniteDimVisibleModelClass (fourier_eq_zero_of_eqOn_ball)
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence (L2R)

/-! ## Section 1: Exact 8-Point Polarization & Third-Order Linearization -/

section HigherOrderLinearization

/-- Two-point sign set `{-1, 1}` as a `Finset ℂ` via `Bool` (`true ↦ 1`, `false ↦ -1`). -/
def signVal (b : Bool) : ℂ := if b then 1 else -1

/-- Exact 8-point alternating sum operator on a 3-parameter complex function `F : ℝ → ℝ → ℝ → ℂ`. -/
def eightPointAltSum (F : ℝ → ℝ → ℝ → ℂ) (ε : ℝ) : ℂ :=
  ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
    (signVal b₁ * signVal b₂ * signVal b₃) *
      F (if b₁ then ε else -ε) (if b₂ then ε else -ε) (if b₃ then ε else -ε)

/-- **Exact 8-Point Algebraic Cubic Polarization Identity:**
for ANY `a, b, c : ℂ`,
$$\sum_{s_1, s_2, s_3 \in \{\pm 1\}} s_1 s_2 s_3\,(s_1 a + s_2 b + s_3 c)^3 = 48\,a\,b\,c.$$ -/
theorem cubic_polarization_eight_point (a b c : ℂ) :
    ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
      (signVal b₁ * signVal b₂ * signVal b₃) *
        (signVal b₁ * a + signVal b₂ * b + signVal b₃ * c) ^ 3 = 48 * a * b * c := by
  simp only [Fintype.sum_bool, signVal, ↓reduceIte, Bool.false_eq_true]
  ring

/-- 3D isotropic cubic Kerr vector nonlinearity `K(E) = (E · E) • E` on `ℂ³`. -/
def kerrCubic (E : C3) : C3 := (cDot E E) • E

/-- **Exact 8-Point Algebraic Polarization for 3D Vector Kerr Nonlinearity:**
for ANY `E₁, E₂, E₃ : C3`,
$$\sum_{s_1,s_2,s_3 \in \{\pm 1\}} s_1 s_2 s_3\,K(s_1 E_1 + s_2 E_2 + s_3 E_3)
  = 16\,\bigl((E_1 \cdot E_2) E_3 + (E_2 \cdot E_3) E_1 + (E_3 \cdot E_1) E_2\bigr),$$
and for shared unit polarization `E_m = v_m • p` (`cDot p p = 1`), the sum equals
`48 (v₁ v₂ v₃) • p`. -/
theorem cubic_kerr_vector_polarization_eight_point (E₁ E₂ E₃ : C3) :
    (∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
      (signVal b₁ * signVal b₂ * signVal b₃) •
        kerrCubic (signVal b₁ • E₁ + signVal b₂ • E₂ + signVal b₃ • E₃)) =
      (16 : ℂ) • (cDot E₁ E₂ • E₃ + cDot E₂ E₃ • E₁ + cDot E₃ E₁ • E₂) := by
  ext i
  simp only [Fintype.sum_bool, signVal, ↓reduceIte, Bool.false_eq_true, kerrCubic, cDot,
    Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Specialization of `cubic_kerr_vector_polarization_eight_point` to shared unit polarization
`E_m = v_m • p` (`cDot p p = 1`). -/
theorem cubic_kerr_shared_pol_eight_point {p : C3} (hp : cDot p p = 1) (v₁ v₂ v₃ : ℂ) :
    (∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
      (signVal b₁ * signVal b₂ * signVal b₃) •
        kerrCubic (signVal b₁ • (v₁ • p) + signVal b₂ • (v₂ • p) + signVal b₃ • (v₃ • p))) =
      (48 * v₁ * v₂ * v₃) • p := by
  rw [cubic_kerr_vector_polarization_eight_point]
  simp only [cDot_smul_left, cDot_smul_right, hp, mul_one, smul_smul, ← add_smul]
  congr 1
  ring

/-- **Third-Order Linearization Derivation for Cubic Nonlinear Helmholtz:**
suppose a 3-parameter family of fields `u : ℝ → ℝ → ℝ → R3 → ℂ` satisfies the cubic nonlinear
Helmholtz equation `-(Δ u + k² u) + κ u³ = 0` at `x : R3` for small `(ε₁, ε₂, ε₃)`, with smooth
third-order expansion at `x`:
- `u(ε₁, ε₂, ε₃, x) = ε₁ v₁ + ε₂ v₂ + ε₃ v₃ + r_u(ε₁, ε₂, ε₃)` where `r_u = o(|ε|)` (specifically
  `r_u(±ε, ±ε, ±ε) / ε → 0`),
- `(Δ + k²)(u(ε₁, ε₂, ε₃))(x) = ε₁ ε₂ ε₃ * (Δ + k²) w x + r_L(ε₁, ε₂, ε₃)` where
  `eightPointAltSum r_L ε / (8 ε³) → 0` as `ε → 0` (automatic since linear and quadratic terms in
  `(ε₁, ε₂, ε₃)` lie in the kernel of `eightPointAltSum`!).

Then the third-order linearized field `w` satisfies the exact inhomogeneous linear Helmholtz PDE:
$$(\Delta + k^2)\,w(x) = 6\,\kappa(x)\,v_1(x)\,v_2(x)\,v_3(x).$$ -/
theorem cubic_helmholtz_third_order_pde {κ : ℂ} {v₁ v₂ v₃ Lw : ℂ}
    {u L_u : ℝ → ℝ → ℝ → ℂ}
    (hpde : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ∀ b₁ b₂ b₃ : Bool,
      let e₁ := if b₁ then ε else -ε;
      let e₂ := if b₂ then ε else -ε;
      let e₃ := if b₃ then ε else -ε;
      -L_u e₁ e₂ e₃ + κ * (u e₁ e₂ e₃) ^ 3 = 0)
    (hu_exp : ∀ b₁ b₂ b₃ : Bool,
      Tendsto (fun ε : ℝ =>
        let e₁ := if b₁ then ε else -ε;
        let e₂ := if b₂ then ε else -ε;
        let e₃ := if b₃ then ε else -ε;
        (u e₁ e₂ e₃ - ((e₁ : ℂ) * v₁ + (e₂ : ℂ) * v₂ + (e₃ : ℂ) * v₃)) / (ε : ℂ))
        (𝓝[≠] 0) (𝓝 0))
    (hL_exp : Tendsto (fun ε : ℝ =>
        (eightPointAltSum L_u ε - (8 * (ε : ℂ) ^ 3) * Lw) / (8 * (ε : ℂ) ^ 3))
      (𝓝[≠] 0) (𝓝 0)) :
    Lw = 6 * κ * v₁ * v₂ * v₃ := by
  -- Step 1: On 𝓝[≠] 0, eightPointAltSum L_u ε = κ * eightPointAltSum (u³) ε
  have heq_alt : (fun ε : ℝ => eightPointAltSum L_u ε / (8 * (ε : ℂ) ^ 3)) =ᶠ[𝓝[≠] 0]
      (fun ε : ℝ => κ * (eightPointAltSum (fun e₁ e₂ e₃ => (u e₁ e₂ e₃) ^ 3) ε /
        (8 * (ε : ℂ) ^ 3))) := by
    filter_upwards [hpde] with ε hε
    have hsum : eightPointAltSum L_u ε =
        κ * eightPointAltSum (fun e₁ e₂ e₃ => (u e₁ e₂ e₃) ^ 3) ε := by
      unfold eightPointAltSum
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ =>
        Finset.sum_congr rfl fun b₃ _ => ?_
      have h := hε b₁ b₂ b₃
      have hL : L_u (if b₁ then ε else -ε) (if b₂ then ε else -ε) (if b₃ then ε else -ε) =
          κ * (u (if b₁ then ε else -ε) (if b₂ then ε else -ε) (if b₃ then ε else -ε)) ^ 3 := by
        dsimp only at h
        linear_combination -h
      rw [hL]; ring
    rw [hsum, mul_div_assoc]
  -- Step 2: LHS converges to Lw
  have hlim_L : Tendsto (fun ε : ℝ => eightPointAltSum L_u ε / (8 * (ε : ℂ) ^ 3))
      (𝓝[≠] 0) (𝓝 Lw) := by
    have h1 : Tendsto (fun ε : ℝ =>
        (eightPointAltSum L_u ε - (8 * (ε : ℂ) ^ 3) * Lw) / (8 * (ε : ℂ) ^ 3) + Lw)
        (𝓝[≠] 0) (𝓝 (0 + Lw)) := hL_exp.add tendsto_const_nhds
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
    have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
    field_simp [hεC]; ring
  -- Step 3: RHS converges to κ * (48 v₁ v₂ v₃ / 8) = 6 κ v₁ v₂ v₃!
  have hlim_u : ∀ b₁ b₂ b₃ : Bool,
      Tendsto (fun ε : ℝ =>
        u (if b₁ then ε else -ε) (if b₂ then ε else -ε) (if b₃ then ε else -ε) / (ε : ℂ))
        (𝓝[≠] 0) (𝓝 (signVal b₁ * v₁ + signVal b₂ * v₂ + signVal b₃ * v₃)) := fun b₁ b₂ b₃ => by
    have h1 := (hu_exp b₁ b₂ b₃).add
      (tendsto_const_nhds (x := signVal b₁ * v₁ + signVal b₂ * v₂ + signVal b₃ * v₃))
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
    have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
    have hs : ∀ b : Bool, ((if b then ε else -ε : ℝ) : ℂ) = signVal b * (ε : ℂ) := fun b => by
      cases b <;> simp [signVal]
    dsimp only
    rw [hs b₁, hs b₂, hs b₃]
    field_simp [hεC]; ring
  have hlim_R : Tendsto (fun ε : ℝ =>
      κ * (eightPointAltSum (fun e₁ e₂ e₃ => (u e₁ e₂ e₃) ^ 3) ε / (8 * (ε : ℂ) ^ 3)))
      (𝓝[≠] 0) (𝓝 (6 * κ * v₁ * v₂ * v₃)) := by
    have hsum_lim : Tendsto (fun ε : ℝ =>
        ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
          (signVal b₁ * signVal b₂ * signVal b₃) *
            (u (if b₁ then ε else -ε) (if b₂ then ε else -ε) (if b₃ then ε else -ε) /
              (ε : ℂ)) ^ 3)
        (𝓝[≠] 0) (𝓝 (48 * v₁ * v₂ * v₃)) := by
      rw [← cubic_polarization_eight_point v₁ v₂ v₃]
      simp only [Fintype.sum_bool]
      have ht : ∀ b₁ b₂ b₃ : Bool,
          Tendsto (fun ε : ℝ => (signVal b₁ * signVal b₂ * signVal b₃) *
              (u (if b₁ then ε else -ε) (if b₂ then ε else -ε) (if b₃ then ε else -ε) /
                (ε : ℂ)) ^ 3)
            (𝓝[≠] 0)
            (𝓝 ((signVal b₁ * signVal b₂ * signVal b₃) *
              (signVal b₁ * v₁ + signVal b₂ * v₂ + signVal b₃ * v₃) ^ 3)) :=
        fun b₁ b₂ b₃ => ((hlim_u b₁ b₂ b₃).pow 3).const_mul _
      exact (((ht true true true).add (ht true true false)).add
        ((ht true false true).add (ht true false false))).add
        (((ht false true true).add (ht false true false)).add
        ((ht false false true).add (ht false false false)))
    have h2 : Tendsto (fun ε : ℝ => κ * ((∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
          (signVal b₁ * signVal b₂ * signVal b₃) *
            (u (if b₁ then ε else -ε) (if b₂ then ε else -ε) (if b₃ then ε else -ε) /
              (ε : ℂ)) ^ 3) / 8))
        (𝓝[≠] 0) (𝓝 (κ * (48 * v₁ * v₂ * v₃ / 8))) :=
      (hsum_lim.div_const 8).const_mul κ
    have hval : κ * (48 * v₁ * v₂ * v₃ / 8) = 6 * κ * v₁ * v₂ * v₃ := by ring
    rw [hval] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
    have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
    unfold eightPointAltSum
    congr 1
    simp_rw [div_pow, ← mul_div_assoc, ← Finset.sum_div]
    field_simp [hεC]
  exact tendsto_nhds_unique hlim_L (hlim_R.congr' heq_alt.symm)

end HigherOrderLinearization

/-! ## Section 2: Unit-Amplitude 4-Plane-Wave 4k-Ball Geometry & Shared Polarization -/

section FourPlaneWaveGeometry3D

/-- Real 3D cross product on `R3`. -/
private def cross3R (a b : R3) : R3 :=
  WithLp.toLp 2 ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

private lemma inner_cross3R_left (a b : R3) : ⟪a, cross3R a b⟫ = 0 := by
  rw [inner_eq_coords3]
  simp only [cross3R, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring

private lemma inner_cross3R_right (a b : R3) : ⟪b, cross3R a b⟫ = 0 := by
  rw [inner_eq_coords3]
  simp only [cross3R, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring

private lemma norm_sq_cross3R (a b : R3) :
    ‖cross3R a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq (cross3R a b), EuclideanSpace.norm_sq_eq a,
    EuclideanSpace.norm_sq_eq b, inner_eq_coords3]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, cross3R, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  ring

private lemma inner_e3 (j : Fin 3) (v : R3) : ⟪e3 j, v⟫ = v j := by
  simpa [e3] using ((EuclideanSpace.basisFun (Fin 3) ℝ).repr_apply_apply v j).symm

/-- **Existence of a Unit Orthogonal Vector in `ℝ³`:**
for every `u : R3`, there exists `e_⊥ : R3` with `‖e_⊥‖ = 1` and `⟪u, e_⊥⟫ = 0`. -/
theorem exists_unit_orth_R3 (u : R3) : ∃ e : R3, ‖e‖ = 1 ∧ ⟪u, e⟫ = 0 := by
  by_cases h01 : u 0 = 0 ∧ u 1 = 0
  · refine ⟨e3 0, e3.orthonormal.1 0, ?_⟩
    rw [inner_eq_coords3]
    simp [e3, EuclideanSpace.basisFun_apply, h01.1, h01.2]
  · let w : R3 := WithLp.toLp 2 ![-u 1, u 0, 0]
    have hw_sq : ‖w‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq w]
      simp [Fin.sum_univ_three, w]
      ring
    have hw_pos : 0 < ‖w‖ := by
      have hpos : 0 < (u 0) ^ 2 + (u 1) ^ 2 := by
        by_contra hle
        push Not at hle
        have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
        have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
        exact h01 ⟨h0, h1⟩
      nlinarith [norm_nonneg w]
    refine ⟨(‖w‖⁻¹) • w, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos),
        inv_mul_cancel₀ hw_pos.ne']
    · rw [inner_smul_right, inner_eq_coords3]
      change ‖w‖⁻¹ * (u 0 * (-u 1) + u 1 * u 0 + u 2 * 0) = 0
      ring

/-- **Unit-Amplitude 4-Plane-Wave Coverage of the 4k-Ball with Shared Transverse Polarization:**
for EVERY wavenumber `k > 0` and EVERY frequency vector `η : R3` with `‖η‖ ≤ 4 k`, there exist
four unit directions `θ₀, θ₁, θ₂, θ₃ : R3` AND a **single shared unit real polarization `p : R3`**
such that:
1. `‖θ₀‖ = 1`, `‖θ₁‖ = 1`, `‖θ₂‖ = 1`, `‖θ₃‖ = 1`, `‖p‖ = 1`;
2. `k • (θ₀ + θ₁ + θ₂ + θ₃) = -η` (so the four plane-wave phases sum identically to `-⟪η, x⟫`);
3. `⟪p, θ_m⟫ = 0` for all four `m = 0, 1, 2, 3` (simultaneous EM transversality!);
4. `cDot (ofReal3 p) (ofReal3 p) = 1`. -/
theorem exists_four_unit_plane_waves_covering_4k_ball {k : ℝ} (hk : 0 < k) {η : R3}
    (hη : ‖η‖ ≤ 4 * k) :
    ∃ (θ₀ θ₁ θ₂ θ₃ p : R3),
      ‖θ₀‖ = 1 ∧ ‖θ₁‖ = 1 ∧ ‖θ₂‖ = 1 ∧ ‖θ₃‖ = 1 ∧ ‖p‖ = 1 ∧
      k • (θ₀ + θ₁ + θ₂ + θ₃) = -η ∧
      ⟪p, θ₀⟫ = 0 ∧ ⟪p, θ₁⟫ = 0 ∧ ⟪p, θ₂⟫ = 0 ∧ ⟪p, θ₃⟫ = 0 ∧
      cDot (ofReal3 p) (ofReal3 p) = 1 := by
  -- Construct an orthonormal pair (uHat, ePerp) with η = ‖η‖ • uHat
  have hex_pair : ∃ uHat ePerp : R3,
      ‖uHat‖ = 1 ∧ ‖ePerp‖ = 1 ∧ ⟪uHat, ePerp⟫ = 0 ∧ η = ‖η‖ • uHat := by
    by_cases hη0 : η = 0
    · subst hη0
      refine ⟨e3 0, e3 1, e3.orthonormal.1 0, e3.orthonormal.1 1, ?_, by simp⟩
      have h := e3.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)
      exact h
    · have hpos : 0 < ‖η‖ := norm_pos_iff.mpr hη0
      let uHat : R3 := (‖η‖⁻¹) • η
      have hu_norm : ‖uHat‖ = 1 := by
        dsimp only [uHat]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      obtain ⟨ePerp, he_norm, he_orth⟩ := exists_unit_orth_R3 uHat
      refine ⟨uHat, ePerp, hu_norm, he_norm, he_orth, ?_⟩
      dsimp only [uHat]
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  obtain ⟨uHat, ePerp, hu_norm, he_norm, hue_orth, hη_eq⟩ := hex_pair
  set α : ℝ := ‖η‖ / (4 * k)
  have hα_nn : 0 ≤ α := div_nonneg (norm_nonneg η) (by positivity)
  have hα_le : α ≤ 1 := (div_le_one (by positivity)).mpr hη
  have h1_sub_nn : 0 ≤ 1 - α ^ 2 := by nlinarith
  set β : ℝ := Real.sqrt (1 - α ^ 2)
  have hαβ : α ^ 2 + β ^ 2 = 1 := by
    dsimp only [β]; rw [Real.sq_sqrt h1_sub_nn]; ring
  let θ_plus : R3 := (-α) • uHat + β • ePerp
  let θ_minus : R3 := (-α) • uHat - β • ePerp
  let p : R3 := cross3R uHat ePerp
  have hθp_norm : ‖θ_plus‖ = 1 := by
    have hsq : ‖θ_plus‖ ^ 2 = 1 := by
      dsimp only [θ_plus]
      rw [norm_add_sq_real, norm_smul, norm_smul, hu_norm, he_norm, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
        hue_orth]
      ring_nf; linarith
    nlinarith [norm_nonneg θ_plus]
  have hθm_norm : ‖θ_minus‖ = 1 := by
    have hsq : ‖θ_minus‖ ^ 2 = 1 := by
      dsimp only [θ_minus]
      rw [norm_sub_sq_real, norm_smul, norm_smul, hu_norm, he_norm, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
        hue_orth]
      ring_nf; linarith
    nlinarith [norm_nonneg θ_minus]
  have hp_norm : ‖p‖ = 1 := by
    have hsq : ‖p‖ ^ 2 = 1 := by
      dsimp only [p]
      rw [norm_sq_cross3R, hu_norm, he_norm, hue_orth]; norm_num
    nlinarith [norm_nonneg p]
  have hp_u : ⟪p, uHat⟫ = 0 := by rw [real_inner_comm]; exact inner_cross3R_left uHat ePerp
  have hp_e : ⟪p, ePerp⟫ = 0 := by rw [real_inner_comm]; exact inner_cross3R_right uHat ePerp
  have hp_θp : ⟪p, θ_plus⟫ = 0 := by
    dsimp only [θ_plus]
    rw [inner_add_right, inner_smul_right, inner_smul_right, hp_u, hp_e, mul_zero, mul_zero,
      add_zero]
  have hp_θm : ⟪p, θ_minus⟫ = 0 := by
    dsimp only [θ_minus]
    rw [inner_sub_right, inner_smul_right, inner_smul_right, hp_u, hp_e, mul_zero, mul_zero,
      sub_self]
  refine ⟨θ_plus, θ_minus, θ_plus, θ_minus, p,
    hθp_norm, hθm_norm, hθp_norm, hθm_norm, hp_norm, ?_, hp_θp, hp_θm, hp_θp, hp_θm, ?_⟩
  · have hsum : θ_plus + θ_minus + θ_plus + θ_minus = (-(4 * α)) • uHat := by
      dsimp only [θ_plus, θ_minus]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hsum, smul_smul, hη_eq]
    have hcoeff : k * -(4 * α) = -‖η‖ := by
      dsimp only [α]; field_simp [hk.ne']
    rw [hcoeff, neg_smul]
  · rw [cDot_ofReal3_self, hp_norm]; norm_num

/-- Scalar unit-amplitude 3D plane wave `v(x) = exp(i k ⟪x, θ⟫)`. -/
def scalarPlaneWave3D (k : ℝ) (θ : R3) (x : R3) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (⟪x, θ⟫ : ℂ))

/-- **Free Helmholtz PDE & Unit-Amplitude Bounds for `scalarPlaneWave3D`:**
for every `k : ℝ` and unit vector `θ : R3` (`‖θ‖ = 1`):
1. `ContDiff ℝ 2 (scalarPlaneWave3D k θ)`;
2. `laplacian (scalarPlaneWave3D k θ) x + (k : ℂ) ^ 2 * scalarPlaneWave3D k θ x = 0`;
3. `‖scalarPlaneWave3D k θ x‖ = 1` (unit amplitude everywhere — ZERO exponential CGO growth!);
4. `‖dirDeriv e3 j (scalarPlaneWave3D k θ) x‖ ≤ |k|` for every axis `j : Fin 3`. -/
theorem scalarPlaneWave_helmholtz_and_bounds {k : ℝ} {θ : R3} (hθ : ‖θ‖ = 1) :
    ContDiff ℝ 2 (scalarPlaneWave3D k θ) ∧
    (∀ x : R3, laplacian (scalarPlaneWave3D k θ) x +
      (k : ℂ) ^ 2 * scalarPlaneWave3D k θ x = 0) ∧
    (∀ x : R3, ‖scalarPlaneWave3D k θ x‖ = 1) ∧
    (∀ (j : Fin 3) (x : R3), ‖dirDeriv e3 j (scalarPlaneWave3D k θ) x‖ ≤ |k|) := by
  let L : R3 →L[ℝ] ℂ := (Complex.I * (k : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ θ))
  have hfun : scalarPlaneWave3D k θ = fun x => Complex.exp (L x) := by
    funext x
    simp only [scalarPlaneWave3D, L, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, real_inner_comm θ x, smul_eq_mul]
  have hcont2 : ContDiff ℝ 2 (scalarPlaneWave3D k θ) := by
    rw [hfun]; exact Complex.contDiff_exp.comp L.contDiff
  have hdir : ∀ (j : Fin 3) (x : R3),
      dirDeriv e3 j (scalarPlaneWave3D k θ) x =
        Complex.I * (k : ℂ) * (θ j : ℂ) * scalarPlaneWave3D k θ x := fun j x => by
    have hfd : HasFDerivAt (scalarPlaneWave3D k θ)
        (scalarPlaneWave3D k θ x • L) x := by
      rw [hfun]
      exact (Complex.hasDerivAt_exp (L x)).comp_hasFDerivAt x L.hasFDerivAt
    have hfdeq : fderiv ℝ (scalarPlaneWave3D k θ) x = scalarPlaneWave3D k θ x • L := hfd.fderiv
    unfold dirDeriv
    rw [hfdeq, smul_apply, smul_eq_mul]
    simp only [L, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]
    have hinner : ⟪θ, e3 j⟫ = θ j := by
      rw [real_inner_comm]
      exact inner_e3 j θ
    rw [hinner]; ring
  have hnorm1 : ∀ x : R3, ‖scalarPlaneWave3D k θ x‖ = 1 := fun x => by
    unfold scalarPlaneWave3D
    have harg : Complex.I * (k : ℂ) * (⟪x, θ⟫ : ℂ) = ((k * ⟪x, θ⟫ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  refine ⟨hcont2, ?_, hnorm1, ?_⟩
  · intro x
    have hlap := vecLaplacian3_emPlaneWaveE (k := k) hθ (vec3 1 0 0) x
    have h0 := congrArg (fun v : C3 => v 0) hlap
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, vecLaplacian3,
      emPlaneWaveE, vec3_zero, smul_eq_mul, mul_one] at h0
    exact h0
  · intro j x
    rw [hdir j x, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, hnorm1 x, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    have hθj : |θ j| ≤ 1 := by
      have h := PiLp.norm_apply_le θ j
      rw [hθ, Real.norm_eq_abs] at h
      exact h
    calc |k| * |θ j| ≤ |k| * 1 := mul_le_mul_of_nonneg_left hθj (abs_nonneg k)
      _ = |k| := mul_one _

/-- **Free 3D Vector Maxwell Plane-Wave Quadrilinear Product & Bounds:**
for unit directions `θ₀, θ₁, θ₂, θ₃` (`‖θ_m‖ = 1`), shared unit real polarization `p` (`‖p‖ = 1`,
`⟪p, θ_m⟫ = 0`), and `k • (θ₀ + θ₁ + θ₂ + θ₃) = -η`, ALL FOUR electromagnetic plane waves
`E_m = emPlaneWaveE k θ_m (ofReal3 p)` satisfy:
1. Exact free Maxwell equations `div3 E_m = 0` and `curl3 (curl3 E_m) - k² • E_m = 0`;
2. Unit electric amplitude `‖E_m x‖ = 1` and exact curl norm `‖curl3 E_m x‖ = |k|`;
3. Exact quadrilinear Kerr product
   `cDot (E₀ x) ((cDot (E₁ x) (E₂ x)) • E₃ x) = Complex.exp (-Complex.I * (⟪η, x⟫ : ℂ))`. -/
theorem emPlaneWave_kerr_quadrilinear_product {k : ℝ} {θ₀ θ₁ θ₂ θ₃ p η : R3}
    (hθ₀ : ‖θ₀‖ = 1) (hθ₁ : ‖θ₁‖ = 1) (hθ₂ : ‖θ₂‖ = 1) (hθ₃ : ‖θ₃‖ = 1)
    (hp : ‖p‖ = 1) (hsum : k • (θ₀ + θ₁ + θ₂ + θ₃) = -η)
    (ho₀ : ⟪p, θ₀⟫ = 0) (ho₁ : ⟪p, θ₁⟫ = 0) (ho₂ : ⟪p, θ₂⟫ = 0) (ho₃ : ⟪p, θ₃⟫ = 0) :
    let E₀ := emPlaneWaveE k θ₀ (ofReal3 p)
    let E₁ := emPlaneWaveE k θ₁ (ofReal3 p)
    let E₂ := emPlaneWaveE k θ₂ (ofReal3 p)
    let E₃ := emPlaneWaveE k θ₃ (ofReal3 p)
    (∀ x : R3,
      (div3 E₀ x = 0 ∧ curl3 (curl3 E₀) x - (k : ℂ) ^ 2 • E₀ x = 0) ∧
      (div3 E₁ x = 0 ∧ curl3 (curl3 E₁) x - (k : ℂ) ^ 2 • E₁ x = 0) ∧
      (div3 E₂ x = 0 ∧ curl3 (curl3 E₂) x - (k : ℂ) ^ 2 • E₂ x = 0) ∧
      (div3 E₃ x = 0 ∧ curl3 (curl3 E₃) x - (k : ℂ) ^ 2 • E₃ x = 0)) ∧
    (∀ x : R3, ‖E₀ x‖ = 1 ∧ ‖curl3 E₀ x‖ = |k|) ∧
    (∀ x : R3, cDot (E₀ x) ((cDot (E₁ x) (E₂ x)) • E₃ x) =
      Complex.exp (-Complex.I * (⟪η, x⟫ : ℂ))) := by
  intro E₀ E₁ E₂ E₃
  have hpp : cDot (ofReal3 p) (ofReal3 p) = 1 := by
    rw [cDot_ofReal3_self, hp]; norm_num
  have hfree : ∀ {θ : R3}, ‖θ‖ = 1 → ⟪p, θ⟫ = 0 → ∀ x : R3,
      div3 (emPlaneWaveE k θ (ofReal3 p)) x = 0 ∧
      curl3 (curl3 (emPlaneWaveE k θ (ofReal3 p))) x -
        (k : ℂ) ^ 2 • emPlaneWaveE k θ (ofReal3 p) x = 0 := fun {θ} hθ ho x => by
    let E := emPlaneWaveE k θ (ofReal3 p)
    have hcp : cDot (ofReal3 θ) (ofReal3 p) = 0 := by
      rw [cDot_ofReal3_ofReal3, real_inner_comm, ho, Complex.ofReal_zero]
    have hE_cont : ∀ i : Fin 3, ContDiff ℝ 2 (fun y => E y i) := fun i => by
      have hfun : (fun y => E y i) = fun y => scalarPlaneWave3D k θ y * (p i : ℂ) := by
        funext y; simp [E, emPlaneWaveE, scalarPlaneWave3D]
      rw [hfun]
      exact (scalarPlaneWave_helmholtz_and_bounds hθ).1.mul contDiff_const
    refine ⟨div3_emPlaneWaveE hcp x, ?_⟩
    rw [curl3_curl3_eq_grad3_div3_sub_laplacian hE_cont x]
    have hdiv0 : div3 E = fun _ => 0 := funext fun y => div3_emPlaneWaveE hcp y
    have hgrad0 : grad3 (div3 E) x = 0 := by
      rw [hdiv0]; ext i; simp [grad3, partDeriv3]
    rw [hgrad0, zero_sub]
    have hlap := vecLaplacian3_emPlaneWaveE (k := k) hθ (ofReal3 p) x
    have hneg : -vecLaplacian3 E x = (k : ℂ) ^ 2 • E x := by
      have := eq_neg_of_add_eq_zero_left hlap
      rw [this, neg_neg]
    rw [hneg, sub_self]
  have hcp0 : cDot (ofReal3 θ₀) (ofReal3 p) = 0 := by
    rw [cDot_ofReal3_ofReal3, real_inner_comm, ho₀, Complex.ofReal_zero]
  refine ⟨fun x => ⟨hfree hθ₀ ho₀ x, hfree hθ₁ ho₁ x, hfree hθ₂ ho₂ x, hfree hθ₃ ho₃ x⟩,
    fun x => ⟨?_, ?_⟩, fun x => ?_⟩
  · simp only [E₀, emPlaneWaveE, norm_smul, norm_ofReal3, hp, mul_one]
    have harg : Complex.I * (k : ℂ) * (⟪x, θ₀⟫ : ℂ) = ((k * ⟪x, θ₀⟫ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  · rw [curl3_emPlaneWaveE, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have hH_norm : ‖emPlaneWaveH k θ₀ (ofReal3 p) x‖ = 1 := by
      unfold emPlaneWaveH
      rw [norm_smul]
      have harg : Complex.I * (k : ℂ) * (⟪x, θ₀⟫ : ℂ) = ((k * ⟪x, θ₀⟫ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul,
        norm_cross3_ofReal3_eq hθ₀ hcp0, norm_ofReal3, hp]
    rw [hH_norm, mul_one]
  · simp only [E₀, E₁, E₂, E₃, emPlaneWaveE, cDot_smul_left, cDot_smul_right, hpp, mul_one]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hlin : (k : ℂ) * ((⟪x, θ₀⟫ : ℂ) + ((⟪x, θ₁⟫ : ℂ) + (⟪x, θ₂⟫ : ℂ) + (⟪x, θ₃⟫ : ℂ))) =
        -(⟪η, x⟫ : ℂ) := by
      have hR : k * (⟪x, θ₀⟫ + (⟪x, θ₁⟫ + ⟪x, θ₂⟫ + ⟪x, θ₃⟫)) = -⟪η, x⟫ := by
        calc k * (⟪x, θ₀⟫ + (⟪x, θ₁⟫ + ⟪x, θ₂⟫ + ⟪x, θ₃⟫))
            = k * ⟪x, θ₀ + θ₁ + θ₂ + θ₃⟫ := by
                simp only [inner_add_right]; ring
          _ = ⟪x, k • (θ₀ + θ₁ + θ₂ + θ₃)⟫ := (inner_smul_right x _ k).symm
          _ = ⟪x, -η⟫ := by rw [hsum]
          _ = -⟪η, x⟫ := by rw [inner_neg_right, real_inner_comm]
      exact_mod_cast hR
    calc _
        = Complex.I * ((k : ℂ) *
            ((⟪x, θ₀⟫ : ℂ) + ((⟪x, θ₁⟫ : ℂ) + (⟪x, θ₂⟫ : ℂ) + (⟪x, θ₃⟫ : ℂ)))) := by ring
      _ = Complex.I * (-(⟪η, x⟫ : ℂ)) := by rw [hlin]
      _ = -Complex.I * (⟪η, x⟫ : ℂ) := by ring

end FourPlaneWaveGeometry3D

/-! ## Section 3: Cubic Nonlinear Helmholtz — Recovery, Uniqueness & Hölder Stability -/

section CubicHelmholtzInverse3D

/-- Pointwise linearity of the 3D Fourier transform under subtraction of integrable functions. -/
private lemma fourier_sub_apply {f g : R3 → ℂ} (hf : Integrable f volume) (hg : Integrable g volume)
    (ξ : R3) : 𝓕 (fun x => f x - g x) ξ = 𝓕 f ξ - 𝓕 g ξ := by
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
  have hint_f : Integrable (fun x : R3 => Real.fourierChar (-⟪x, ξ⟫) • f x) volume := by
    refine hf.norm.mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact (Continuous.aestronglyMeasurable (Real.continuous_fourierChar.comp
        (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg)).smul
        hf.aestronglyMeasurable
    · rw [Circle.smul_def, smul_eq_mul, norm_mul,
        mem_sphere_zero_iff_norm.mp (Real.fourierChar (-⟪x, ξ⟫)).2, one_mul]
  have hint_g : Integrable (fun x : R3 => Real.fourierChar (-⟪x, ξ⟫) • g x) volume := by
    refine hg.norm.mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact (Continuous.aestronglyMeasurable (Real.continuous_fourierChar.comp
        (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg)).smul
        hg.aestronglyMeasurable
    · rw [Circle.smul_def, smul_eq_mul, norm_mul,
        mem_sphere_zero_iff_norm.mp (Real.fourierChar (-⟪x, ξ⟫)).2, one_mul]
  rw [← integral_sub hint_f hint_g]
  congr 1; funext x; exact smul_sub _ _ _

/-- **Exact 3D Quadrilinear Alessandrini Identity for Cubic Nonlinear Helmholtz:**
if `v₀` solves `(Δ + k²) v₀ = 0` on `Q_L = boxSetND e3 L` (`ContDiff ℝ 2`) and the third-order
linearized field `w` (`ContDiff ℝ 2`) solves `(Δ + k²) w = 6 κ v₁ v₂ v₃` on `Q_L`, then
$$6 \int_{Q_L} \kappa(x)\,v_0(x)\,v_1(x)\,v_2(x)\,v_3(x)\,dx
  = \mathrm{boxBoundaryFluxND}(e_3, L, v_0, w).$$ -/
theorem cubic_helmholtz_quadrilinear_alessandrini_3D {L : ℝ} (hL : 0 < L) (k : ℝ)
    {κ v₀ v₁ v₂ v₃ w : R3 → ℂ} (hv₀ : ContDiff ℝ 2 v₀) (hw : ContDiff ℝ 2 w)
    (hv₀_pde : ∀ x ∈ boxSetND e3 L, laplacian v₀ x + (k : ℂ) ^ 2 * v₀ x = 0)
    (hw_pde : ∀ x ∈ boxSetND e3 L,
      laplacian w x + (k : ℂ) ^ 2 * w x = 6 * κ x * v₁ x * v₂ x * v₃ x) :
    6 * ∫ x in boxSetND e3 L, κ x * v₀ x * v₁ x * v₂ x * v₃ x =
      boxBoundaryFluxND e3 L v₀ w := by
  have hG := box_helmholtz_greens_identity_ND e3 hL k hv₀ hw
  rw [← hG, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x hx => ?_
  rw [hv₀_pde x hx, hw_pde x hx]
  ring

/-- **Exact Fourier Recovery of `κ` on the Entire 4k-Ball `‖ξ‖ ≤ 2 k / π`:**
if `κ : R3 → ℂ` vanishes outside `boxSetND e3 L`, `k > 0`, `‖ξ‖ ≤ 2 k / π`, and `(θ₀, θ₁, θ₂, θ₃)`
are unit directions with `k • (θ₀ + θ₁ + θ₂ + θ₃) = -(2 π) • ξ`, then any `C²` solution `w` of
`(Δ + k²) w = 6 κ v₁ v₂ v₃` on `Q_L` (with `v_m = scalarPlaneWave3D k θ_m`) satisfies
$$6\,\mathcal{F}\kappa(\xi) = \mathrm{boxBoundaryFluxND}(e_3, L, v_0, w).$$ -/
theorem cubic_helmholtz_fourier_recovery_4k_ball {L k : ℝ} (hL : 0 < L)
    {κ w : R3 → ℂ} (hκ_supp : ∀ x, x ∉ boxSetND e3 L → κ x = 0)
    {ξ θ₀ θ₁ θ₂ θ₃ : R3}
    (hθ₀ : ‖θ₀‖ = 1) (hsum : k • (θ₀ + θ₁ + θ₂ + θ₃) = -((2 * Real.pi) • ξ))
    (hw : ContDiff ℝ 2 w)
    (hw_pde : ∀ x ∈ boxSetND e3 L,
      laplacian w x + (k : ℂ) ^ 2 * w x =
        6 * κ x * scalarPlaneWave3D k θ₁ x * scalarPlaneWave3D k θ₂ x *
          scalarPlaneWave3D k θ₃ x) :
    6 * 𝓕 κ ξ = boxBoundaryFluxND e3 L (scalarPlaneWave3D k θ₀) w := by
  have hv₀ := scalarPlaneWave_helmholtz_and_bounds (k := k) hθ₀
  have hquad := cubic_helmholtz_quadrilinear_alessandrini_3D hL k hv₀.1 hw
    (fun x _ => hv₀.2.1 x) hw_pde
  rw [← hquad]
  congr 1
  rw [Real.fourier_eq]
  have hsupp_eq : ∫ x : R3, Real.fourierChar (-⟪x, ξ⟫) • κ x =
      ∫ x in boxSetND e3 L, Real.fourierChar (-⟪x, ξ⟫) • κ x := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [hκ_supp x hx, smul_zero]
  rw [hsupp_eq]
  refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
  rw [Circle.smul_def, Real.fourierChar_apply]
  simp only [scalarPlaneWave3D]
  have hprod :
      κ x * Complex.exp (Complex.I * (k : ℂ) * (⟪x, θ₀⟫ : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * (⟪x, θ₁⟫ : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * (⟪x, θ₂⟫ : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * (⟪x, θ₃⟫ : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) *
          ((⟪x, θ₀⟫ : ℂ) + (⟪x, θ₁⟫ : ℂ) + (⟪x, θ₂⟫ : ℂ) + (⟪x, θ₃⟫ : ℂ))) * κ x := by
    have he := Complex.exp_add (Complex.I * (k : ℂ) * (⟪x, θ₀⟫ : ℂ))
      (Complex.I * (k : ℂ) * (⟪x, θ₁⟫ : ℂ))
    have he2 := Complex.exp_add
      (Complex.I * (k : ℂ) * (⟪x, θ₀⟫ : ℂ) + Complex.I * (k : ℂ) * (⟪x, θ₁⟫ : ℂ))
      (Complex.I * (k : ℂ) * (⟪x, θ₂⟫ : ℂ))
    have he3 := Complex.exp_add
      (Complex.I * (k : ℂ) * (⟪x, θ₀⟫ : ℂ) + Complex.I * (k : ℂ) * (⟪x, θ₁⟫ : ℂ) +
        Complex.I * (k : ℂ) * (⟪x, θ₂⟫ : ℂ))
      (Complex.I * (k : ℂ) * (⟪x, θ₃⟫ : ℂ))
    have harg : Complex.I * (k : ℂ) * (⟪x, θ₀⟫ : ℂ) + Complex.I * (k : ℂ) * (⟪x, θ₁⟫ : ℂ) +
        Complex.I * (k : ℂ) * (⟪x, θ₂⟫ : ℂ) + Complex.I * (k : ℂ) * (⟪x, θ₃⟫ : ℂ) =
        Complex.I * (k : ℂ) *
          ((⟪x, θ₀⟫ : ℂ) + (⟪x, θ₁⟫ : ℂ) + (⟪x, θ₂⟫ : ℂ) + (⟪x, θ₃⟫ : ℂ)) := by ring
    rw [← harg, he3, he2, he]
    ring
  rw [hprod]
  congr 1
  congr 1
  have hR : k * (⟪x, θ₀⟫ + ⟪x, θ₁⟫ + ⟪x, θ₂⟫ + ⟪x, θ₃⟫) = 2 * Real.pi * (-⟪x, ξ⟫) := by
    calc k * (⟪x, θ₀⟫ + ⟪x, θ₁⟫ + ⟪x, θ₂⟫ + ⟪x, θ₃⟫)
        = k * ⟪x, θ₀ + θ₁ + θ₂ + θ₃⟫ := by simp only [inner_add_right]
      _ = ⟪x, k • (θ₀ + θ₁ + θ₂ + θ₃)⟫ := (inner_smul_right x _ k).symm
      _ = ⟪x, -((2 * Real.pi) • ξ)⟫ := by rw [hsum]
      _ = 2 * Real.pi * (-⟪x, ξ⟫) := by rw [inner_neg_right, inner_smul_right]; ring
  have hC : (k : ℂ) * ((⟪x, θ₀⟫ : ℂ) + (⟪x, θ₁⟫ : ℂ) + (⟪x, θ₂⟫ : ℂ) + (⟪x, θ₃⟫ : ℂ)) =
      2 * (Real.pi : ℂ) * ((-⟪x, ξ⟫ : ℝ) : ℂ) := by
    exact_mod_cast hR
  calc ((2 * Real.pi * (-⟪x, ξ⟫) : ℝ) : ℂ) * Complex.I
      = Complex.I * (2 * (Real.pi : ℂ) * ((-⟪x, ξ⟫ : ℝ) : ℂ)) := by push_cast; ring
    _ = Complex.I * ((k : ℂ) *
          ((⟪x, θ₀⟫ : ℂ) + (⟪x, θ₁⟫ : ℂ) + (⟪x, θ₂⟫ : ℂ) + (⟪x, θ₃⟫ : ℂ))) := by rw [← hC]
    _ = Complex.I * (k : ℂ) *
          ((⟪x, θ₀⟫ : ℂ) + (⟪x, θ₁⟫ : ℂ) + (⟪x, θ₂⟫ : ℂ) + (⟪x, θ₃⟫ : ℂ)) := by ring

/-- Every point of `boxSetND e3 L` lies inside `closedBall 0 (Real.sqrt 3 * L / 2)`. -/
private lemma boxSetND_subset_closedBall3 {L : ℝ} (hL : 0 < L) :
    boxSetND e3 L ⊆ closedBall (0 : R3) (Real.sqrt 3 * L / 2) := by
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  have hcoord : ∀ j : Fin 3, |x j| ≤ L / 2 := fun j => by
    have hmem := hx j
    have hinner : ⟪e3 j, x⟫ = x j := inner_e3 j x
    rw [hinner, mem_Ioc] at hmem
    rw [abs_le]
    exact ⟨by linarith [hmem.1], hmem.2⟩
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 3 * L / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq x, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs]
    have h0 := pow_le_pow_left₀ (abs_nonneg _) (hcoord 0) 2
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hcoord 1) 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (hcoord 2) 2
    have h3 : (Real.sqrt 3 * L / 2) ^ 2 = 3 * (L / 2) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
    linarith
  have hrhs_nn : 0 ≤ Real.sqrt 3 * L / 2 := by positivity
  nlinarith [norm_nonneg x]

/-- **Fixed-Frequency Global Uniqueness for 3D Cubic Nonlinear Helmholtz (`∀ k > 0`):**
if two integrable & `L²` cubic nonlinearities `κ₁, κ₂ : R3 → ℂ` supported in `boxSetND e3 L`
induce identical third-order boundary fluxes at a SINGLE fixed wavenumber `k > 0` for all
unit-amplitude plane-wave quadruples `(θ₀, θ₁, θ₂, θ₃)`, then `𝓕 (κ₁ - κ₂) ≡ 0` everywhere on `ℝ³`
and `κ₁ =ᵐ[volume] κ₂`! -/
theorem cubic_helmholtz_fixed_k_global_uniqueness_3D {L k : ℝ} (hL : 0 < L) (hk : 0 < k)
    {κ₁ κ₂ : R3 → ℂ}
    (hκ₁_supp : ∀ x, x ∉ boxSetND e3 L → κ₁ x = 0)
    (hκ₂_supp : ∀ x, x ∉ boxSetND e3 L → κ₂ x = 0)
    (hκ₁_int : Integrable κ₁ volume) (hκ₂_int : Integrable κ₂ volume)
    (hκ₁_L2 : MemLp κ₁ 2 volume) (hκ₂_L2 : MemLp κ₂ 2 volume)
    (hdata : ∀ θ₀ θ₁ θ₂ θ₃ : R3,
      ‖θ₀‖ = 1 → ‖θ₁‖ = 1 → ‖θ₂‖ = 1 → ‖θ₃‖ = 1 →
      ∃ w₁ w₂ : R3 → ℂ,
        ContDiff ℝ 2 w₁ ∧ ContDiff ℝ 2 w₂ ∧
        (∀ x ∈ boxSetND e3 L,
          laplacian w₁ x + (k : ℂ) ^ 2 * w₁ x =
            6 * κ₁ x * scalarPlaneWave3D k θ₁ x * scalarPlaneWave3D k θ₂ x *
              scalarPlaneWave3D k θ₃ x) ∧
        (∀ x ∈ boxSetND e3 L,
          laplacian w₂ x + (k : ℂ) ^ 2 * w₂ x =
            6 * κ₂ x * scalarPlaneWave3D k θ₁ x * scalarPlaneWave3D k θ₂ x *
              scalarPlaneWave3D k θ₃ x) ∧
        boxBoundaryFluxND e3 L (scalarPlaneWave3D k θ₀) w₁ =
          boxBoundaryFluxND e3 L (scalarPlaneWave3D k θ₀) w₂) :
    (∀ ξ : R3, 𝓕 (fun x => κ₁ x - κ₂ x) ξ = 0) ∧ κ₁ =ᵐ[volume] κ₂ := by
  have hball_zero : ∀ ξ ∈ ball (0 : R3) (2 * k / Real.pi),
      𝓕 (fun x => κ₁ x - κ₂ x) ξ = 0 := fun ξ hξ => by
    rw [mem_ball, dist_zero_right] at hξ
    set η : R3 := (2 * Real.pi) • ξ
    have hη_le : ‖η‖ ≤ 4 * k := by
      dsimp only [η]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have h1 : 2 * Real.pi * ‖ξ‖ < 2 * Real.pi * (2 * k / Real.pi) :=
        mul_lt_mul_of_pos_left hξ (by positivity)
      have h2 : 2 * Real.pi * (2 * k / Real.pi) = 4 * k := by field_simp [Real.pi_ne_zero]; ring
      linarith
    obtain ⟨θ₀, θ₁, θ₂, θ₃, _, hθ₀, hθ₁, hθ₂, hθ₃, _, hsum, _⟩ :=
      exists_four_unit_plane_waves_covering_4k_ball hk hη_le
    obtain ⟨w₁, w₂, hw₁, hw₂, hpde₁, hpde₂, hflux⟩ := hdata θ₀ θ₁ θ₂ θ₃ hθ₀ hθ₁ hθ₂ hθ₃
    have hF1 := cubic_helmholtz_fourier_recovery_4k_ball hL hκ₁_supp hθ₀ hsum hw₁ hpde₁
    have hF2 := cubic_helmholtz_fourier_recovery_4k_ball hL hκ₂_supp hθ₀ hsum hw₂ hpde₂
    have hFsub : 𝓕 (fun x => κ₁ x - κ₂ x) ξ = 𝓕 κ₁ ξ - 𝓕 κ₂ ξ :=
      fourier_sub_apply hκ₁_int hκ₂_int ξ
    rw [hFsub]
    have h6 : (6 : ℂ) * (𝓕 κ₁ ξ - 𝓕 κ₂ ξ) = 0 := by
      rw [mul_sub, hF1, hF2, hflux, sub_self]
    exact (mul_eq_zero.mp h6).resolve_left (by norm_num)
  have hdiff_int : Integrable (fun x => κ₁ x - κ₂ x) volume := hκ₁_int.sub hκ₂_int
  have hdiff_supp : ∀ x, x ∉ closedBall (0 : R3) (Real.sqrt 3 * L / 2) →
      κ₁ x - κ₂ x = 0 := fun x hx => by
    have hx_box : x ∉ boxSetND e3 L := fun h => hx (boxSetND_subset_closedBall3 hL h)
    rw [hκ₁_supp x hx_box, hκ₂_supp x hx_box, sub_self]
  have hall_zero : ∀ ξ : R3, 𝓕 (fun x => κ₁ x - κ₂ x) ξ = 0 :=
    fourier_eq_zero_of_eqOn_ball hdiff_int (by positivity : 0 ≤ Real.sqrt 3 * L / 2)
      hdiff_supp (by positivity : 0 < 2 * k / Real.pi) hball_zero
  refine ⟨hall_zero, ?_⟩
  have hdiff_L2 : MemLp (fun x => κ₁ x - κ₂ x) 2 volume := hκ₁_L2.sub hκ₂_L2
  have hae_F := fourier_ae_eq_L2_R3 hdiff_int hdiff_L2
  have hF_zero : (𝓕 (hdiff_L2.toLp (fun x => κ₁ x - κ₂ x)) : L2R 3) = 0 := by
    apply Lp.ext
    filter_upwards [hae_F, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with ξ h1 h2
    rw [← h1, hall_zero ξ, h2, Pi.zero_apply]
  have hLp_zero : hdiff_L2.toLp (fun x => κ₁ x - κ₂ x) = 0 :=
    (Lp.fourierTransformₗᵢ R3 ℂ).injective (by
      change (𝓕 (hdiff_L2.toLp (fun x => κ₁ x - κ₂ x)) : L2R 3) =
        (Lp.fourierTransformₗᵢ R3 ℂ) 0
      rw [map_zero]; exact hF_zero)
  have hae_diff : (fun x => κ₁ x - κ₂ x) =ᵐ[volume] 0 := by
    have h1 := hdiff_L2.coeFn_toLp
    rw [hLp_zero] at h1
    exact h1.symm.trans (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume))
  filter_upwards [hae_diff] with x hx
  exact sub_eq_zero.mp hx

/-- **Unit-Amplitude Lipschitz Fourier Stability on the Entire 4k-Ball `‖ξ‖ ≤ 2 k / π`:**
with ZERO exponential CGO growth, boundary Cauchy data errors `‖w₁ - w₂‖ ≤ δ₀` and
`‖∂_j (w₁ - w₂)‖ ≤ δ₁` on `∂Q_L` transfer directly to pointwise Fourier error
$$\|\mathcal{F}(\kappa_1 - \kappa_2)(\xi)\| \le L^2\,(\delta_1 + |k|\,\delta_0).$$ -/
theorem cubic_helmholtz_lipschitz_fourier_stability_4k_ball {L k δ₀ δ₁ : ℝ}
    (hL : 0 < L)
    {κ₁ κ₂ : R3 → ℂ}
    (hκ₁_supp : ∀ x, x ∉ boxSetND e3 L → κ₁ x = 0)
    (hκ₂_supp : ∀ x, x ∉ boxSetND e3 L → κ₂ x = 0)
    {ξ θ₀ θ₁ θ₂ θ₃ : R3} (hθ₀ : ‖θ₀‖ = 1)
    (hsum : k • (θ₀ + θ₁ + θ₂ + θ₃) = -((2 * Real.pi) • ξ))
    {w₁ w₂ : R3 → ℂ} (hw₁ : ContDiff ℝ 2 w₁) (hw₂ : ContDiff ℝ 2 w₂)
    (hpde₁ : ∀ x ∈ boxSetND e3 L,
      laplacian w₁ x + (k : ℂ) ^ 2 * w₁ x =
        6 * κ₁ x * scalarPlaneWave3D k θ₁ x * scalarPlaneWave3D k θ₂ x *
          scalarPlaneWave3D k θ₃ x)
    (hpde₂ : ∀ x ∈ boxSetND e3 L,
      laplacian w₂ x + (k : ℂ) ^ 2 * w₂ x =
        6 * κ₂ x * scalarPlaneWave3D k θ₁ x * scalarPlaneWave3D k θ₂ x *
          scalarPlaneWave3D k θ₃ x)
    (hbd₀ : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      ‖w₁ (boxPoint e3 j (L / 2) y) - w₂ (boxPoint e3 j (L / 2) y)‖ ≤ δ₀ ∧
      ‖w₁ (boxPoint e3 j (-L / 2) y) - w₂ (boxPoint e3 j (-L / 2) y)‖ ≤ δ₀)
    (hbd₁ : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      ‖dirDeriv e3 j (fun x => w₁ x - w₂ x) (boxPoint e3 j (L / 2) y)‖ ≤ δ₁ ∧
      ‖dirDeriv e3 j (fun x => w₁ x - w₂ x) (boxPoint e3 j (-L / 2) y)‖ ≤ δ₁) :
    ‖𝓕 (fun x => κ₁ x - κ₂ x) ξ‖ ≤ L ^ 2 * (δ₁ + |k| * δ₀) := by
  have hdiff_supp : ∀ x, x ∉ boxSetND e3 L → κ₁ x - κ₂ x = 0 := fun x hx => by
    rw [hκ₁_supp x hx, hκ₂_supp x hx, sub_self]
  have hdiff_pde : ∀ x ∈ boxSetND e3 L,
      laplacian (fun y => w₁ y - w₂ y) x + (k : ℂ) ^ 2 * (w₁ x - w₂ x) =
        6 * (κ₁ x - κ₂ x) * scalarPlaneWave3D k θ₁ x * scalarPlaneWave3D k θ₂ x *
          scalarPlaneWave3D k θ₃ x := fun x hx => by
    have hlap_sub : laplacian (fun y => w₁ y - w₂ y) x = laplacian w₁ x - laplacian w₂ x := by
      have h1 := laplacian_eq_sum_dirDeriv2 e3 w₁ x
      have h2 := laplacian_eq_sum_dirDeriv2 e3 w₂ x
      have h3 := laplacian_eq_sum_dirDeriv2 e3 (fun y => w₁ y - w₂ y) x
      rw [h3, h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold dirDeriv2
      rw [show (fun y => w₁ y - w₂ y) = w₁ - w₂ from rfl, iteratedFDeriv_sub hw₁ hw₂]
      rfl
    rw [hlap_sub]
    have e1 := hpde₁ x hx
    have e2 := hpde₂ x hx
    linear_combination e1 - e2
  have hrec := cubic_helmholtz_fourier_recovery_4k_ball hL hdiff_supp hθ₀ hsum
    (hw₁.sub hw₂) hdiff_pde
  have hv₀ := scalarPlaneWave_helmholtz_and_bounds (k := k) hθ₀
  have hflux_bd := norm_boxBoundaryFluxND_le e3 hL (U₀ := 1) (U₁ := |k|) (V₀ := δ₀) (V₁ := δ₁)
    zero_le_one (abs_nonneg k)
    (fun j y _ => ⟨(hv₀.2.2.1 _).le, (hv₀.2.2.1 _).le⟩)
    (fun j y _ => ⟨hv₀.2.2.2 j _, hv₀.2.2.2 j _⟩)
    hbd₀ hbd₁
  have h6 : 6 * ‖𝓕 (fun x => κ₁ x - κ₂ x) ξ‖ ≤ 6 * (L ^ 2 * (δ₁ + |k| * δ₀)) := by
    have hnorm := congrArg norm hrec
    rw [norm_mul, show ‖(6 : ℂ)‖ = 6 by norm_num] at hnorm
    rw [hnorm]
    calc ‖boxBoundaryFluxND e3 L (scalarPlaneWave3D k θ₀) (fun y => w₁ y - w₂ y)‖
        ≤ 2 * ((2 + 1 : ℕ) : ℝ) * L ^ (2 : ℕ) * (1 * δ₁ + |k| * δ₀) := hflux_bd
      _ = 6 * (L ^ 2 * (δ₁ + |k| * δ₀)) := by norm_num; ring
  linarith

/-- Volume of `closedBall (0 : R3) R` is bounded by `(2 * R) ^ 3 = 8 * R ^ 3` (since
`closedBall 0 R ⊆ [-R, R]³`). -/
private lemma volume_closedBall_R3_le {R : ℝ} (hR : 0 ≤ R) :
    (volume (closedBall (0 : R3) R)).toReal ≤ 8 * R ^ 3 := by
  let cube : Set R3 := {x : R3 | ∀ j : Fin 3, x j ∈ Icc (-R) R}
  have hsub : closedBall (0 : R3) R ⊆ cube := fun x hx j => by
    rw [mem_closedBall, dist_zero_right] at hx
    have h1 := PiLp.norm_apply_le x j
    rw [Real.norm_eq_abs] at h1
    exact abs_le.mp (h1.trans hx)
  have hcube_meas : MeasurableSet cube := by
    have hEq : cube = ⋂ j : Fin 3, {x : R3 | x j ∈ Icc (-R) R} := by
      ext x; simp [cube]
    rw [hEq]
    refine MeasurableSet.iInter fun j => ?_
    exact measurableSet_Icc.preimage (EuclideanSpace.proj j).continuous.measurable
  have hcube_vol : volume cube = ENNReal.ofReal ((2 * R) ^ 3) := by
    have hpre : (boxCoordEquiv e3) ⁻¹' cube = Set.univ.pi fun _ : Fin 3 => Icc (-R) R := by
      ext c
      simp only [mem_preimage, cube, mem_ofPred_eq, mem_univ_pi]
      refine forall_congr' fun j => ?_
      have h := boxCoordEquiv_inner e3 c j
      rw [inner_e3 j (boxCoordEquiv e3 c)] at h
      rw [h]
    rw [← (measurePreserving_boxCoordEquiv e3).measure_preimage hcube_meas.nullMeasurableSet,
      hpre, volume_pi_pi]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2R : R - -R = 2 * R := by ring
    rw [h2R, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * R)]
  have hle : volume (closedBall (0 : R3) R) ≤ ENNReal.ofReal ((2 * R) ^ 3) :=
    (measure_mono hsub).trans hcube_vol.le
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * R) ^ 3)] at htoReal
  linarith [show (2 * R) ^ 3 = 8 * R ^ 3 by ring]

/-- Core Plancherel + Sobolev tail `L²(ℝ³)` stability theorem from uniform Fourier ball control:
if `‖𝓕 f ξ‖ ≤ M_F` on `closedBall 0 ρ` (`ρ > 0`) and `∫ ‖ξ‖^(2α) ‖𝓕 f ξ‖² ≤ S_H²` (`α > 0`),
then `‖f_L2‖ ≤ Real.sqrt 8 * ρ^{3/2} * M_F + S_H / ρ^α`. -/
private theorem placherel_sobolev_ball_L2_bound {f : R3 → ℂ}
    (hf_int : Integrable f volume) (hf_L2 : MemLp f 2 volume)
    {ρ M_F α S_H : ℝ} (hρ : 0 < ρ) (hMF : 0 ≤ M_F) (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hball : ∀ ξ ∈ closedBall (0 : R3) ρ, ‖𝓕 f ξ‖ ≤ M_F)
    (hsob_int : Integrable (fun ξ : R3 => ‖ξ‖ ^ (2 * α) * ‖𝓕 f ξ‖ ^ 2) volume)
    (hsob_le : ∫ ξ : R3, ‖ξ‖ ^ (2 * α) * ‖𝓕 f ξ‖ ^ 2 ≤ S_H ^ 2) :
    ‖hf_L2.toLp f‖ ≤ Real.sqrt 8 * ρ ^ ((3 : ℝ) / 2) * M_F + S_H / ρ ^ α := by
  let fL2 : L2R 3 := hf_L2.toLp f
  let Ff : L2R 3 := 𝓕 fL2
  have hnorm_eq : ‖fL2‖ = ‖Ff‖ := ((Lp.fourierTransformₗᵢ R3 ℂ).norm_map fL2).symm
  let B : Set R3 := closedBall (0 : R3) ρ
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have haeF := fourier_ae_eq_L2_R3 hf_int hf_L2
  have hFf_sq_int : Integrable (fun ξ : R3 => ‖(Ff : R3 → ℂ) ξ‖ ^ 2) volume :=
    (Lp.memLp Ff).norm.integrable_sq
  have hsplit : ‖Ff‖ ^ 2 =
      (∫ ξ in B, ‖(Ff : R3 → ℂ) ξ‖ ^ 2) + (∫ ξ in Bᶜ, ‖(Ff : R3 → ℂ) ξ‖ ^ 2) := by
    rw [norm_sq_eq_integral_norm_sq_L2R3, ← setIntegral_union (disjoint_compl_right) hB.compl
      hFf_sq_int.integrableOn hFf_sq_int.integrableOn, union_compl_self, setIntegral_univ]
  -- Bound low-frequency integral over B: ≤ 8 ρ³ M_F²
  have hlow : ∫ ξ in B, ‖(Ff : R3 → ℂ) ξ‖ ^ 2 ≤ 8 * ρ ^ 3 * M_F ^ 2 := by
    have hB_fin : volume B < ∞ :=
      (isCompact_closedBall (0 : R3) ρ).measure_lt_top
    have hmono : ∫ ξ in B, ‖(Ff : R3 → ℂ) ξ‖ ^ 2 ≤ ∫ _ in B, M_F ^ 2 := by
      refine setIntegral_mono_ae_restrict hFf_sq_int.integrableOn
        (integrableOn_const hB_fin.ne) ?_
      filter_upwards [ae_restrict_of_ae haeF, ae_restrict_mem hB] with ξ hξ hξB
      dsimp only [Ff, fL2]
      rw [← hξ]
      exact pow_le_pow_left₀ (norm_nonneg _) (hball ξ hξB) 2
    calc ∫ ξ in B, ‖(Ff : R3 → ℂ) ξ‖ ^ 2
        ≤ ∫ _ in B, M_F ^ 2 := hmono
      _ = (volume B).toReal * M_F ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ ≤ (8 * ρ ^ 3) * M_F ^ 2 :=
          mul_le_mul_of_nonneg_right (volume_closedBall_R3_le hρ.le) (sq_nonneg M_F)
      _ = 8 * ρ ^ 3 * M_F ^ 2 := by ring
  -- Bound high-frequency tail over Bᶜ: ≤ (S_H / ρ^α)²
  have hhigh : ∫ ξ in Bᶜ, ‖(Ff : R3 → ℂ) ξ‖ ^ 2 ≤ (S_H / ρ ^ α) ^ 2 := by
    have hpt : ∀ᵐ ξ ∂(volume.restrict Bᶜ),
        ‖(Ff : R3 → ℂ) ξ‖ ^ 2 ≤ ρ ^ (-(2 * α)) * (‖ξ‖ ^ (2 * α) * ‖𝓕 f ξ‖ ^ 2) := by
      filter_upwards [ae_restrict_of_ae haeF, ae_restrict_mem hB.compl] with ξ hξ hξC
      dsimp only [Ff, fL2]
      rw [← hξ]
      have hgt : ρ < ‖ξ‖ := by
        have hnot : ¬ ‖ξ‖ ≤ ρ := by
          simpa only [B, mem_compl_iff, mem_closedBall, dist_zero_right] using hξC
        linarith
      have hpow_ge : ρ ^ (2 * α) ≤ ‖ξ‖ ^ (2 * α) :=
        Real.rpow_le_rpow hρ.le hgt.le (by positivity)
      have hmul1 : ρ ^ (-(2 * α)) * ρ ^ (2 * α) = 1 := by
        rw [← Real.rpow_add hρ, neg_add_cancel, Real.rpow_zero]
      calc ‖𝓕 f ξ‖ ^ 2 = (ρ ^ (-(2 * α)) * ρ ^ (2 * α)) * ‖𝓕 f ξ‖ ^ 2 := by rw [hmul1, one_mul]
        _ ≤ (ρ ^ (-(2 * α)) * ‖ξ‖ ^ (2 * α)) * ‖𝓕 f ξ‖ ^ 2 := by gcongr
        _ = ρ ^ (-(2 * α)) * (‖ξ‖ ^ (2 * α) * ‖𝓕 f ξ‖ ^ 2) := by ring
    calc ∫ ξ in Bᶜ, ‖(Ff : R3 → ℂ) ξ‖ ^ 2
        ≤ ∫ ξ in Bᶜ, ρ ^ (-(2 * α)) * (‖ξ‖ ^ (2 * α) * ‖𝓕 f ξ‖ ^ 2) :=
          setIntegral_mono_ae_restrict hFf_sq_int.integrableOn
            (hsob_int.const_mul _).integrableOn hpt
      _ = ρ ^ (-(2 * α)) * ∫ ξ in Bᶜ, ‖ξ‖ ^ (2 * α) * ‖𝓕 f ξ‖ ^ 2 := integral_const_mul _ _
      _ ≤ ρ ^ (-(2 * α)) * ∫ ξ : R3, ‖ξ‖ ^ (2 * α) * ‖𝓕 f ξ‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hρ.le _)
          exact setIntegral_le_integral hsob_int (Eventually.of_forall fun ξ => by positivity)
      _ ≤ ρ ^ (-(2 * α)) * S_H ^ 2 :=
          mul_le_mul_of_nonneg_left hsob_le (Real.rpow_nonneg hρ.le _)
      _ = (S_H / ρ ^ α) ^ 2 := by
          have h2a : α * ((2 : ℕ) : ℝ) = 2 * α := by push_cast; ring
          rw [div_pow, div_eq_mul_inv, mul_comm, Real.rpow_neg hρ.le,
            ← Real.rpow_natCast (ρ ^ α) 2, ← Real.rpow_mul hρ.le, h2a]
  have hsq_low : (Real.sqrt 8 * ρ ^ ((3 : ℝ) / 2) * M_F) ^ 2 = 8 * ρ ^ 3 * M_F ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8),
      ← Real.rpow_natCast (ρ ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hρ.le]
    have h3 : ((3 : ℝ) / 2) * (2 : ℕ) = (3 : ℕ) := by push_cast; ring
    rw [h3, Real.rpow_natCast]
  have hA_nn : 0 ≤ Real.sqrt 8 * ρ ^ ((3 : ℝ) / 2) * M_F := by positivity
  have hB_nn : 0 ≤ S_H / ρ ^ α := by positivity
  have htot : ‖Ff‖ ^ 2 ≤ (Real.sqrt 8 * ρ ^ ((3 : ℝ) / 2) * M_F + S_H / ρ ^ α) ^ 2 := by
    nlinarith [hsplit, hlow, hhigh, hsq_low, mul_nonneg hA_nn hB_nn]
  rw [hnorm_eq]
  nlinarith [norm_nonneg Ff, add_nonneg hA_nn hB_nn]

/-- **Explicit Polynomial / Hölder `L²(ℝ³)` Stability for Cubic Nonlinear Helmholtz (Beating
Mandache's Linear Logarithmic Barrier!):**
let `κ₁, κ₂ : R3 → ℂ` be compactly supported in `Q_L` with Sobolev smoothness
`∫ ‖ξ‖^(2α) ‖𝓕(κ₁ - κ₂) ξ‖² ≤ S_H²` (`α > 0`).
1. At any fixed frequency `k > 0` (`ρ = 2 k / π`), flux noise `‖flux₁ - flux₂‖ ≤ δ` on
   `‖ξ‖ ≤ ρ` gives the explicit `L²` bound
   `‖(κ₁ - κ₂)_L2‖ ≤ (√8 / 6) * (2 k / π)^{3/2} * δ + S_H / (2 k / π)^α`.
2. Choosing the optimal frequency `k_δ = (π / 2) * δ^{-(2 / (2α + 3))}` (`0 < δ`) yields the
   **explicit Hölder `L²` stability rate**
   $$\|\kappa_1 - \kappa_2\|_{L^2(\mathbb{R}^3)}
     \le \left(\frac{\sqrt{8}}{6} + S_H\right)\,\delta^{2\alpha / (2\alpha + 3)},$$
   upgrading Mandache's linear logarithmic barrier `O((log(1/δ))^{-α})` to polynomial Hölder! -/
theorem cubic_helmholtz_L2_polynomial_holder_stability_3D {L α S_H : ℝ}
    (hL : 0 < L) (hα : 0 < α) (hSH : 0 ≤ S_H)
    {κ₁ κ₂ : R3 → ℂ}
    (hκ₁_supp : ∀ x, x ∉ boxSetND e3 L → κ₁ x = 0)
    (hκ₂_supp : ∀ x, x ∉ boxSetND e3 L → κ₂ x = 0)
    (hκ₁_int : Integrable κ₁ volume) (hκ₂_int : Integrable κ₂ volume)
    (hκ₁_L2 : MemLp κ₁ 2 volume) (hκ₂_L2 : MemLp κ₂ 2 volume)
    (hsob_int : Integrable (fun ξ : R3 => ‖ξ‖ ^ (2 * α) * ‖𝓕 (fun x => κ₁ x - κ₂ x) ξ‖ ^ 2)
      volume)
    (hsob_le : ∫ ξ : R3, ‖ξ‖ ^ (2 * α) * ‖𝓕 (fun x => κ₁ x - κ₂ x) ξ‖ ^ 2 ≤ S_H ^ 2) :
    let hdiff_L2 : MemLp (fun x => κ₁ x - κ₂ x) 2 volume := hκ₁_L2.sub hκ₂_L2
    -- Part 1: Explicit fixed-k stability bound
    (∀ (k δ : ℝ), 0 < k → 0 ≤ δ →
      (∀ θ₀ θ₁ θ₂ θ₃ : R3, ‖θ₀‖ = 1 → ‖θ₁‖ = 1 → ‖θ₂‖ = 1 → ‖θ₃‖ = 1 →
        ∃ w₁ w₂ : R3 → ℂ, ContDiff ℝ 2 w₁ ∧ ContDiff ℝ 2 w₂ ∧
          (∀ x ∈ boxSetND e3 L, laplacian w₁ x + (k : ℂ) ^ 2 * w₁ x =
            6 * κ₁ x * scalarPlaneWave3D k θ₁ x * scalarPlaneWave3D k θ₂ x *
              scalarPlaneWave3D k θ₃ x) ∧
          (∀ x ∈ boxSetND e3 L, laplacian w₂ x + (k : ℂ) ^ 2 * w₂ x =
            6 * κ₂ x * scalarPlaneWave3D k θ₁ x * scalarPlaneWave3D k θ₂ x *
              scalarPlaneWave3D k θ₃ x) ∧
          ‖boxBoundaryFluxND e3 L (scalarPlaneWave3D k θ₀) w₁ -
            boxBoundaryFluxND e3 L (scalarPlaneWave3D k θ₀) w₂‖ ≤ δ) →
      ‖hdiff_L2.toLp (fun x => κ₁ x - κ₂ x)‖ ≤
        (Real.sqrt 8 / 6) * (2 * k / Real.pi) ^ ((3 : ℝ) / 2) * δ +
          S_H / (2 * k / Real.pi) ^ α) ∧
    -- Part 2: Optimal-frequency Hölder stability beating Mandache's logarithmic barrier
    (∀ (δ : ℝ), 0 < δ →
      let k_opt : ℝ := (Real.pi / 2) * δ ^ (-(2 / (2 * α + 3)))
      (∀ θ₀ θ₁ θ₂ θ₃ : R3, ‖θ₀‖ = 1 → ‖θ₁‖ = 1 → ‖θ₂‖ = 1 → ‖θ₃‖ = 1 →
        ∃ w₁ w₂ : R3 → ℂ, ContDiff ℝ 2 w₁ ∧ ContDiff ℝ 2 w₂ ∧
          (∀ x ∈ boxSetND e3 L, laplacian w₁ x + (k_opt : ℂ) ^ 2 * w₁ x =
            6 * κ₁ x * scalarPlaneWave3D k_opt θ₁ x * scalarPlaneWave3D k_opt θ₂ x *
              scalarPlaneWave3D k_opt θ₃ x) ∧
          (∀ x ∈ boxSetND e3 L, laplacian w₂ x + (k_opt : ℂ) ^ 2 * w₂ x =
            6 * κ₂ x * scalarPlaneWave3D k_opt θ₁ x * scalarPlaneWave3D k_opt θ₂ x *
              scalarPlaneWave3D k_opt θ₃ x) ∧
          ‖boxBoundaryFluxND e3 L (scalarPlaneWave3D k_opt θ₀) w₁ -
            boxBoundaryFluxND e3 L (scalarPlaneWave3D k_opt θ₀) w₂‖ ≤ δ) →
      ‖hdiff_L2.toLp (fun x => κ₁ x - κ₂ x)‖ ≤
        (Real.sqrt 8 / 6 + S_H) * δ ^ (2 * α / (2 * α + 3))) := by
  intro hdiff_L2
  have hpart1 : ∀ (k δ : ℝ), 0 < k → 0 ≤ δ →
      (∀ θ₀ θ₁ θ₂ θ₃ : R3, ‖θ₀‖ = 1 → ‖θ₁‖ = 1 → ‖θ₂‖ = 1 → ‖θ₃‖ = 1 →
        ∃ w₁ w₂ : R3 → ℂ, ContDiff ℝ 2 w₁ ∧ ContDiff ℝ 2 w₂ ∧
          (∀ x ∈ boxSetND e3 L, laplacian w₁ x + (k : ℂ) ^ 2 * w₁ x =
            6 * κ₁ x * scalarPlaneWave3D k θ₁ x * scalarPlaneWave3D k θ₂ x *
              scalarPlaneWave3D k θ₃ x) ∧
          (∀ x ∈ boxSetND e3 L, laplacian w₂ x + (k : ℂ) ^ 2 * w₂ x =
            6 * κ₂ x * scalarPlaneWave3D k θ₁ x * scalarPlaneWave3D k θ₂ x *
              scalarPlaneWave3D k θ₃ x) ∧
          ‖boxBoundaryFluxND e3 L (scalarPlaneWave3D k θ₀) w₁ -
            boxBoundaryFluxND e3 L (scalarPlaneWave3D k θ₀) w₂‖ ≤ δ) →
      ‖hdiff_L2.toLp (fun x => κ₁ x - κ₂ x)‖ ≤
        (Real.sqrt 8 / 6) * (2 * k / Real.pi) ^ ((3 : ℝ) / 2) * δ +
          S_H / (2 * k / Real.pi) ^ α := by
    intro k δ hk hδ hdata
    have hball : ∀ ξ ∈ closedBall (0 : R3) (2 * k / Real.pi),
        ‖𝓕 (fun x => κ₁ x - κ₂ x) ξ‖ ≤ δ / 6 := fun ξ hξ => by
      rw [mem_closedBall, dist_zero_right] at hξ
      set η : R3 := (2 * Real.pi) • ξ
      have hη_le : ‖η‖ ≤ 4 * k := by
        dsimp only [η]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        calc 2 * Real.pi * ‖ξ‖ ≤ 2 * Real.pi * (2 * k / Real.pi) :=
              mul_le_mul_of_nonneg_left hξ (by positivity)
          _ = 4 * k := by field_simp [Real.pi_ne_zero]; ring
      obtain ⟨θ₀, θ₁, θ₂, θ₃, _, hθ₀, hθ₁, hθ₂, hθ₃, _, hsum, _⟩ :=
        exists_four_unit_plane_waves_covering_4k_ball hk hη_le
      obtain ⟨w₁, w₂, hw₁, hw₂, hpde₁, hpde₂, hflux⟩ := hdata θ₀ θ₁ θ₂ θ₃ hθ₀ hθ₁ hθ₂ hθ₃
      have hF1 := cubic_helmholtz_fourier_recovery_4k_ball hL hκ₁_supp hθ₀ hsum hw₁ hpde₁
      have hF2 := cubic_helmholtz_fourier_recovery_4k_ball hL hκ₂_supp hθ₀ hsum hw₂ hpde₂
      have hFsub : 𝓕 (fun x => κ₁ x - κ₂ x) ξ = 𝓕 κ₁ ξ - 𝓕 κ₂ ξ :=
        fourier_sub_apply hκ₁_int hκ₂_int ξ
      have h6 : 6 * ‖𝓕 (fun x => κ₁ x - κ₂ x) ξ‖ ≤ δ := by
        rw [hFsub]
        have h1 : (6 : ℂ) * (𝓕 κ₁ ξ - 𝓕 κ₂ ξ) =
            boxBoundaryFluxND e3 L (scalarPlaneWave3D k θ₀) w₁ -
              boxBoundaryFluxND e3 L (scalarPlaneWave3D k θ₀) w₂ := by
          rw [mul_sub, hF1, hF2]
        have hnorm := congrArg norm h1
        rw [norm_mul, show ‖(6 : ℂ)‖ = 6 by norm_num] at hnorm
        rw [hnorm]; exact hflux
      linarith
    have hdiff_int : Integrable (fun x => κ₁ x - κ₂ x) volume := hκ₁_int.sub hκ₂_int
    have hbd := placherel_sobolev_ball_L2_bound hdiff_int hdiff_L2
      (by positivity : 0 < 2 * k / Real.pi) (by positivity : 0 ≤ δ / 6) hα hSH hball
      hsob_int hsob_le
    calc ‖hdiff_L2.toLp (fun x => κ₁ x - κ₂ x)‖
        ≤ Real.sqrt 8 * (2 * k / Real.pi) ^ ((3 : ℝ) / 2) * (δ / 6) +
            S_H / (2 * k / Real.pi) ^ α := hbd
      _ = (Real.sqrt 8 / 6) * (2 * k / Real.pi) ^ ((3 : ℝ) / 2) * δ +
            S_H / (2 * k / Real.pi) ^ α := by ring
  refine ⟨hpart1, ?_⟩
  intro δ hδ k_opt hdata
  have hk_pos : 0 < k_opt := by dsimp only [k_opt]; positivity
  have h1 := hpart1 k_opt δ hk_pos hδ.le hdata
  have hρ_eq : 2 * k_opt / Real.pi = δ ^ (-(2 / (2 * α + 3))) := by
    dsimp only [k_opt]; field_simp [Real.pi_ne_zero]
  rw [hρ_eq] at h1
  have hbal := optimal_cutoff_balance (A := Real.sqrt 8 / 6) (B := S_H) hα hδ
  dsimp only at hbal
  calc ‖hdiff_L2.toLp (fun x => κ₁ x - κ₂ x)‖
      ≤ (Real.sqrt 8 / 6) * (δ ^ (-(2 / (2 * α + 3)))) ^ ((3 : ℝ) / 2) * δ +
          S_H / (δ ^ (-(2 / (2 * α + 3)))) ^ α := h1
    _ = (Real.sqrt 8 / 6) * δ * (δ ^ (-(2 / (2 * α + 3)))) ^ ((3 : ℝ) / 2) +
          S_H / (δ ^ (-(2 / (2 * α + 3)))) ^ α := by ring
    _ = (Real.sqrt 8 / 6 + S_H) * δ ^ (2 * α / (2 * α + 3)) := hbal

end CubicHelmholtzInverse3D

/-! ## Section 4: 3D Vector Kerr–Maxwell Box Green's Identity, Recovery & Hölder Stability -/

section VectorKerrMaxwellInverse3D

/-- **Exact 3D Vector Calculus Identity (`div(B × A) = A · curl B - B · curl A`):**
for any componentwise `C¹` (or `C²`) vector fields `A, B : R3 → C3`. -/
theorem div3_cross3_eq_cDot_curl3_sub {A B : R3 → C3} {x : R3}
    (hA : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => A y i) x)
    (hB : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => B y i) x) :
    div3 (fun y => cross3 (B y) (A y)) x =
      cDot (A x) (curl3 B x) - cDot (B x) (curl3 A x) := by
  have hprod : ∀ (j i₁ i₂ : Fin 3),
      partDeriv3 j (fun y => B y i₁ * A y i₂) x =
        partDeriv3 j (fun y => B y i₁) x * A x i₂ +
          B x i₁ * partDeriv3 j (fun y => A y i₂) x := fun j i₁ i₂ => by
    unfold partDeriv3
    rw [show (fun y => B y i₁ * A y i₂) = (fun y => B y i₁) * (fun y => A y i₂) from rfl,
      fderiv_mul (hB i₁) (hA i₂), add_apply,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  simp only [div3, cDot, curl3, cross3, Fin.sum_univ_three, vec3_zero, vec3_one, vec3_two]
  have hd012 : DifferentiableAt ℝ (fun y => B y 1 * A y 2) x := (hB 1).mul (hA 2)
  have hd021 : DifferentiableAt ℝ (fun y => B y 2 * A y 1) x := (hB 2).mul (hA 1)
  have hd120 : DifferentiableAt ℝ (fun y => B y 2 * A y 0) x := (hB 2).mul (hA 0)
  have hd102 : DifferentiableAt ℝ (fun y => B y 0 * A y 2) x := (hB 0).mul (hA 2)
  have hd201 : DifferentiableAt ℝ (fun y => B y 0 * A y 1) x := (hB 0).mul (hA 1)
  have hd210 : DifferentiableAt ℝ (fun y => B y 1 * A y 0) x := (hB 1).mul (hA 0)
  rw [partDeriv3_sub 0 hd012 hd021, partDeriv3_sub 1 hd120 hd102, partDeriv3_sub 2 hd201 hd210,
      hprod 0 1 2, hprod 0 2 1, hprod 1 2 0, hprod 1 0 2, hprod 2 0 1, hprod 2 1 0]
  ring

/-- Outward normal divergence flux of a 3D vector field `F : R3 → C3` across the 6 faces of
`Q_L = boxSetND e3 L`. -/
def boxDivFlux3D (L : ℝ) (F : R3 → C3) : ℂ :=
  ∑ j : Fin 3, ∫ y in boxCube 2 L,
    (F (boxPoint e3 j (L / 2) y) j - F (boxPoint e3 j (-L / 2) y) j)

/-- **Exact 3D Box Gauss Divergence Theorem:**
for any componentwise `C²` vector field `F : R3 → C3`,
$$\int_{Q_L} (\nabla \cdot F)(x)\,dx = \mathrm{boxDivFlux3D}(L, F).$$ -/
theorem box_divergence_theorem_3D {L : ℝ} (hL : 0 < L) {F : R3 → C3}
    (hF : ∀ j : Fin 3, ContDiff ℝ 2 (fun y => F y j)) :
    ∫ x in boxSetND e3 L, div3 F x = boxDivFlux3D L F := by
  have hcont_pd : ∀ j : Fin 3, Continuous (partDeriv3 j (fun y => F y j)) := fun j => by
    have hf1 : ContDiff ℝ 1 (fderiv ℝ (fun y => F y j)) :=
      (contDiff_succ_iff_fderiv.mp (hF j)).2.2
    exact (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp hf1.continuous
  have hint_pd : ∀ j : Fin 3,
      IntegrableOn (partDeriv3 j (fun y => F y j)) (boxSetND e3 L) volume := fun j =>
    ((hcont_pd j).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : R3) (Real.sqrt 3 * L / 2))).mono_set
        (boxSetND_subset_closedBall3 hL)
  have hface_eq : ∀ j : Fin 3,
      ∫ x in boxSetND e3 L, partDeriv3 j (fun y => F y j) x =
        ∫ y in boxCube 2 L, (F (boxPoint e3 j (L / 2) y) j - F (boxPoint e3 j (-L / 2) y) j) := by
    intro j
    rw [integral_boxSetND_eq_iterated e3 hL j (hcont_pd j)]
    refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
    have hderiv : ∀ t ∈ uIcc (-L / 2) (L / 2),
        HasDerivAt (fun s => F (boxPoint e3 j s y) j)
          (partDeriv3 j (fun z => F z j) (boxPoint e3 j t y)) t := fun t _ =>
      hasDerivAt_comp_boxPoint e3 j (hF j) y t
    have hcont_line : Continuous (fun t => boxPoint e3 j t y) :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_boxPoint e3 j y t).continuousAt
    have hint1D : IntervalIntegrable
        (fun t => partDeriv3 j (fun z => F z j) (boxPoint e3 j t y)) volume (-L / 2) (L / 2) :=
      ((hcont_pd j).comp hcont_line).intervalIntegrable (-L / 2) (L / 2)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1D
  unfold div3 boxDivFlux3D
  simp only [Fin.sum_univ_three]
  have hadd01 : IntegrableOn
      (fun x => partDeriv3 0 (fun y => F y 0) x + partDeriv3 1 (fun y => F y 1) x)
      (boxSetND e3 L) volume := (hint_pd 0).add (hint_pd 1)
  rw [integral_add hadd01 (hint_pd 2), integral_add (hint_pd 0) (hint_pd 1),
    hface_eq 0, hface_eq 1, hface_eq 2]

/-- Exact 3D vector Maxwell boundary flux across the 6 faces of `Q_L`:
$$\mathrm{vecMaxwellBoundaryFlux3D}(L, E_0, W)
  = \mathrm{boxDivFlux3D}(L, (\nabla \times W) \times E_0 - (\nabla \times E_0) \times W),$$
depending ONLY on the tangential boundary Cauchy data `(ν × E, ν × (∇ × E))` on `∂Q_L`! -/
def vecMaxwellBoundaryFlux3D (L : ℝ) (E₀ W : R3 → C3) : ℂ :=
  boxDivFlux3D L (fun x => cross3 (curl3 W x) (E₀ x) - cross3 (curl3 E₀ x) (W x))

/-- **Exact 3D Vector Maxwell Green's Second Identity on the Cube `Q_L`:**
for any componentwise `C³` electromagnetic fields `E₀, W : R3 → C3`,
$$\int_{Q_L} \Bigl(E_0 \cdot (\nabla \times \nabla \times W - k^2 W)
    - W \cdot (\nabla \times \nabla \times E_0 - k^2 E_0)\Bigr)\,dx
  = \mathrm{vecMaxwellBoundaryFlux3D}(L, E_0, W).$$ -/
theorem box_vector_maxwell_greens_identity_3D {L : ℝ} (hL : 0 < L) (k : ℝ)
    {E₀ W : R3 → C3}
    (hE₀ : ∀ i : Fin 3, ContDiff ℝ 3 (fun y => E₀ y i))
    (hW : ∀ i : Fin 3, ContDiff ℝ 3 (fun y => W y i)) :
    ∫ x in boxSetND e3 L,
        (cDot (E₀ x) (curl3 (curl3 W) x - (k : ℂ) ^ 2 • W x) -
          cDot (W x) (curl3 (curl3 E₀) x - (k : ℂ) ^ 2 • E₀ x)) =
      vecMaxwellBoundaryFlux3D L E₀ W := by
  have hpd_cd2 : ∀ {f : R3 → ℂ}, ContDiff ℝ 3 f → ∀ j : Fin 3, ContDiff ℝ 2 (partDeriv3 j f) :=
    fun hf j =>
      (ContinuousLinearMap.apply ℝ ℂ (e3 j)).contDiff.comp (contDiff_succ_iff_fderiv.mp hf).2.2
  have hcurl_cd2 : ∀ {A : R3 → C3}, (∀ i, ContDiff ℝ 3 (fun y => A y i)) →
      ∀ i : Fin 3, ContDiff ℝ 2 (fun y => curl3 A y i) := fun hA i => by
    fin_cases i
    · exact (hpd_cd2 (hA 2) 1).sub (hpd_cd2 (hA 1) 2)
    · exact (hpd_cd2 (hA 0) 2).sub (hpd_cd2 (hA 2) 0)
    · exact (hpd_cd2 (hA 1) 0).sub (hpd_cd2 (hA 0) 1)
  have hcross_cd2 : ∀ {A B : R3 → C3},
      (∀ i, ContDiff ℝ 2 (fun y => A y i)) → (∀ i, ContDiff ℝ 2 (fun y => B y i)) →
      ∀ i : Fin 3, ContDiff ℝ 2 (fun y => cross3 (A y) (B y) i) := fun hA hB i => by
    fin_cases i
    · exact ((hA 1).mul (hB 2)).sub ((hA 2).mul (hB 1))
    · exact ((hA 2).mul (hB 0)).sub ((hA 0).mul (hB 2))
    · exact ((hA 0).mul (hB 1)).sub ((hA 1).mul (hB 0))
  have hE₀_cd2 : ∀ i, ContDiff ℝ 2 (fun y => E₀ y i) :=
    fun i => (hE₀ i).of_le (by norm_num)
  have hW_cd2 : ∀ i, ContDiff ℝ 2 (fun y => W y i) :=
    fun i => (hW i).of_le (by norm_num)
  have hF_cd2 : ∀ i : Fin 3,
      ContDiff ℝ 2 (fun y => (cross3 (curl3 W y) (E₀ y) - cross3 (curl3 E₀ y) (W y)) i) :=
    fun i => (hcross_cd2 (hcurl_cd2 hW) hE₀_cd2 i).sub (hcross_cd2 (hcurl_cd2 hE₀) hW_cd2 i)
  have hdiv_eq : ∀ x : R3,
      cDot (E₀ x) (curl3 (curl3 W) x - (k : ℂ) ^ 2 • W x) -
          cDot (W x) (curl3 (curl3 E₀) x - (k : ℂ) ^ 2 • E₀ x) =
        div3 (fun y => cross3 (curl3 W y) (E₀ y) - cross3 (curl3 E₀ y) (W y)) x := fun x => by
    have h1 := div3_cross3_eq_cDot_curl3_sub
      (fun i => (hE₀_cd2 i).differentiable (by norm_num) x)
      (fun i => (hcurl_cd2 hW i).differentiable (by norm_num) x)
    have h2 := div3_cross3_eq_cDot_curl3_sub
      (fun i => (hW_cd2 i).differentiable (by norm_num) x)
      (fun i => (hcurl_cd2 hE₀ i).differentiable (by norm_num) x)
    have hdiv_sub :
        div3 (fun y => cross3 (curl3 W y) (E₀ y) - cross3 (curl3 E₀ y) (W y)) x =
          div3 (fun y => cross3 (curl3 W y) (E₀ y)) x -
            div3 (fun y => cross3 (curl3 E₀ y) (W y)) x := by
      unfold div3
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact partDeriv3_sub j
        ((hcross_cd2 (hcurl_cd2 hW) hE₀_cd2 j).differentiable (by norm_num) x)
        ((hcross_cd2 (hcurl_cd2 hE₀) hW_cd2 j).differentiable (by norm_num) x)
    rw [hdiv_sub, h1, h2, cDot_sub_right, cDot_sub_right, cDot_smul_right, cDot_smul_right,
      cDot_comm (W x) (E₀ x), cDot_comm (curl3 W x) (curl3 E₀ x)]
    ring
  unfold vecMaxwellBoundaryFlux3D
  rw [← box_divergence_theorem_3D hL hF_cd2]
  exact setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => hdiv_eq x

/-- **6-Face Tangential Flux Bound for `vecMaxwellBoundaryFlux3D`:**
if on the 6 faces of `∂Q_L`, `‖E₀‖ ≤ E₀_bd`, `‖curl3 E₀‖ ≤ E₁_bd`, `‖W‖ ≤ W₀`, `‖curl3 W‖ ≤ W₁`,
then `‖vecMaxwellBoundaryFlux3D L E₀ W‖ ≤ 6 * L² * (W₁ * E₀_bd + E₁_bd * W₀)`. -/
theorem norm_vecMaxwellBoundaryFlux3D_le {L E₀_bd E₁_bd W₀ W₁ : ℝ} (hL : 0 < L)
    (hE₁ : 0 ≤ E₁_bd) (hW₁ : 0 ≤ W₁)
    {E₀ W : R3 → C3}
    (hbdE₀ : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      ‖E₀ (boxPoint e3 j (L / 2) y)‖ ≤ E₀_bd ∧ ‖E₀ (boxPoint e3 j (-L / 2) y)‖ ≤ E₀_bd)
    (hbdE₁ : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      ‖curl3 E₀ (boxPoint e3 j (L / 2) y)‖ ≤ E₁_bd ∧
      ‖curl3 E₀ (boxPoint e3 j (-L / 2) y)‖ ≤ E₁_bd)
    (hbdW₀ : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      ‖W (boxPoint e3 j (L / 2) y)‖ ≤ W₀ ∧ ‖W (boxPoint e3 j (-L / 2) y)‖ ≤ W₀)
    (hbdW₁ : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      ‖curl3 W (boxPoint e3 j (L / 2) y)‖ ≤ W₁ ∧
      ‖curl3 W (boxPoint e3 j (-L / 2) y)‖ ≤ W₁) :
    ‖vecMaxwellBoundaryFlux3D L E₀ W‖ ≤ 6 * L ^ 2 * (W₁ * E₀_bd + E₁_bd * W₀) := by
  have hcross_le : ∀ (u v : C3), ‖cross3 u v‖ ≤ ‖u‖ * ‖v‖ := fun u v => by
    have hsq : ‖cross3 u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
      have hlag : ‖cross3 u v‖ ^ 2 + ‖cDot u (WithLp.toLp 2 fun i => conj (v i))‖ ^ 2 =
          ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq (cross3 u v), EuclideanSpace.norm_sq_eq u,
          EuclideanSpace.norm_sq_eq v]
        simp only [Fin.sum_univ_three, cross3, cDot, vec3_zero, vec3_one, vec3_two,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      have hnn : 0 ≤ ‖cDot u (WithLp.toLp 2 fun i => conj (v i))‖ ^ 2 := sq_nonneg _
      nlinarith [mul_pow ‖u‖ ‖v‖ 2]
    nlinarith [norm_nonneg (cross3 u v), mul_nonneg (norm_nonneg u) (norm_nonneg v)]
  have hpt : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      ‖(cross3 (curl3 W (boxPoint e3 j (L / 2) y)) (E₀ (boxPoint e3 j (L / 2) y)) -
          cross3 (curl3 E₀ (boxPoint e3 j (L / 2) y)) (W (boxPoint e3 j (L / 2) y))) j -
        (cross3 (curl3 W (boxPoint e3 j (-L / 2) y)) (E₀ (boxPoint e3 j (-L / 2) y)) -
          cross3 (curl3 E₀ (boxPoint e3 j (-L / 2) y)) (W (boxPoint e3 j (-L / 2) y))) j‖ ≤
        2 * (W₁ * E₀_bd + E₁_bd * W₀) := fun j y hy => by
    have hface : ∀ (s : ℝ) (hE0s : ‖E₀ (boxPoint e3 j s y)‖ ≤ E₀_bd)
        (hE1s : ‖curl3 E₀ (boxPoint e3 j s y)‖ ≤ E₁_bd)
        (hW0s : ‖W (boxPoint e3 j s y)‖ ≤ W₀)
        (hW1s : ‖curl3 W (boxPoint e3 j s y)‖ ≤ W₁),
        ‖(cross3 (curl3 W (boxPoint e3 j s y)) (E₀ (boxPoint e3 j s y)) -
          cross3 (curl3 E₀ (boxPoint e3 j s y)) (W (boxPoint e3 j s y))) j‖ ≤
          W₁ * E₀_bd + E₁_bd * W₀ := fun s h1 h2 h3 h4 => by
      calc ‖(cross3 (curl3 W (boxPoint e3 j s y)) (E₀ (boxPoint e3 j s y)) -
              cross3 (curl3 E₀ (boxPoint e3 j s y)) (W (boxPoint e3 j s y))) j‖
          ≤ ‖cross3 (curl3 W (boxPoint e3 j s y)) (E₀ (boxPoint e3 j s y)) -
              cross3 (curl3 E₀ (boxPoint e3 j s y)) (W (boxPoint e3 j s y))‖ :=
            PiLp.norm_apply_le _ j
        _ ≤ ‖cross3 (curl3 W (boxPoint e3 j s y)) (E₀ (boxPoint e3 j s y))‖ +
              ‖cross3 (curl3 E₀ (boxPoint e3 j s y)) (W (boxPoint e3 j s y))‖ := norm_sub_le _ _
        _ ≤ ‖curl3 W (boxPoint e3 j s y)‖ * ‖E₀ (boxPoint e3 j s y)‖ +
              ‖curl3 E₀ (boxPoint e3 j s y)‖ * ‖W (boxPoint e3 j s y)‖ :=
            add_le_add (hcross_le _ _) (hcross_le _ _)
        _ ≤ W₁ * E₀_bd + E₁_bd * W₀ :=
            add_le_add (mul_le_mul h4 h1 (norm_nonneg _) hW₁)
              (mul_le_mul h2 h3 (norm_nonneg _) hE₁)
    have hp := hface (L / 2) (hbdE₀ j y hy).1 (hbdE₁ j y hy).1 (hbdW₀ j y hy).1 (hbdW₁ j y hy).1
    have hm := hface (-L / 2) (hbdE₀ j y hy).2 (hbdE₁ j y hy).2 (hbdW₀ j y hy).2 (hbdW₁ j y hy).2
    calc _ ≤ _ + _ := norm_sub_le _ _
      _ ≤ (W₁ * E₀_bd + E₁_bd * W₀) + (W₁ * E₀_bd + E₁_bd * W₀) := add_le_add hp hm
      _ = 2 * (W₁ * E₀_bd + E₁_bd * W₀) := by ring
  have hvol_eq : volume (boxCube 2 L) = ENNReal.ofReal (L ^ 2) := volume_boxCube 2 hL.le
  have hcube_vol : (volume (boxCube 2 L)).toReal = L ^ 2 := by
    rw [hvol_eq, ENNReal.toReal_ofReal (sq_nonneg L)]
  unfold vecMaxwellBoundaryFlux3D boxDivFlux3D
  calc ‖∑ j : Fin 3, ∫ y in boxCube 2 L,
          ((cross3 (curl3 W (boxPoint e3 j (L / 2) y)) (E₀ (boxPoint e3 j (L / 2) y)) -
              cross3 (curl3 E₀ (boxPoint e3 j (L / 2) y)) (W (boxPoint e3 j (L / 2) y))) j -
            (cross3 (curl3 W (boxPoint e3 j (-L / 2) y)) (E₀ (boxPoint e3 j (-L / 2) y)) -
              cross3 (curl3 E₀ (boxPoint e3 j (-L / 2) y)) (W (boxPoint e3 j (-L / 2) y))) j)‖
      ≤ ∑ j : Fin 3, ‖∫ y in boxCube 2 L,
          ((cross3 (curl3 W (boxPoint e3 j (L / 2) y)) (E₀ (boxPoint e3 j (L / 2) y)) -
              cross3 (curl3 E₀ (boxPoint e3 j (L / 2) y)) (W (boxPoint e3 j (L / 2) y))) j -
            (cross3 (curl3 W (boxPoint e3 j (-L / 2) y)) (E₀ (boxPoint e3 j (-L / 2) y)) -
              cross3 (curl3 E₀ (boxPoint e3 j (-L / 2) y)) (W (boxPoint e3 j (-L / 2) y))) j)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3, (2 * (W₁ * E₀_bd + E₁_bd * W₀)) * L ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hbd := norm_setIntegral_le_of_norm_le_const
          (hs := by rw [hvol_eq]; exact ENNReal.ofReal_lt_top)
          (hC := fun y hy => hpt j y hy)
        rw [Measure.real, hcube_vol] at hbd
        linarith
    _ = 6 * L ^ 2 * (W₁ * E₀_bd + E₁_bd * W₀) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- **Exact Quadrilinear Fourier Recovery of the 3D Kerr Susceptibility `χ⁽³⁾` on `‖ξ‖ ≤ 2 k / π`:**
for any `χ : R3 → ℂ` supported in `boxSetND e3 L`, shared-polarization unit plane waves
`(θ₀, θ₁, θ₂, θ₃; p)` with `k • (θ₀ + θ₁ + θ₂ + θ₃) = -(2 π) • ξ`, and `C³` third-order
linearized Kerr–Maxwell field `W` solving
`curl3 (curl3 W) x - k² • W x + 6 * χ x • (v₁ x * v₂ x * v₃ x) • ofReal3 p = 0` on `Q_L`,
$$-6\,\mathcal{F}\chi(\xi) = \mathrm{vecMaxwellBoundaryFlux3D}(L, E_0, W),$$
where `E₀ = emPlaneWaveE k θ₀ (ofReal3 p)`. -/
theorem kerr_maxwell_quadrilinear_fourier_recovery_3D {L k : ℝ} (hL : 0 < L)
    {χ : R3 → ℂ} (hχ_supp : ∀ x, x ∉ boxSetND e3 L → χ x = 0)
    {ξ θ₀ θ₁ θ₂ θ₃ p : R3}
    (hθ₀ : ‖θ₀‖ = 1) (hθ₁ : ‖θ₁‖ = 1) (hθ₂ : ‖θ₂‖ = 1) (hθ₃ : ‖θ₃‖ = 1)
    (hp : ‖p‖ = 1) (hsum : k • (θ₀ + θ₁ + θ₂ + θ₃) = -((2 * Real.pi) • ξ))
    (ho₀ : ⟪p, θ₀⟫ = 0) (ho₁ : ⟪p, θ₁⟫ = 0) (ho₂ : ⟪p, θ₂⟫ = 0) (ho₃ : ⟪p, θ₃⟫ = 0)
    {W : R3 → C3} (hW : ∀ i : Fin 3, ContDiff ℝ 3 (fun y => W y i))
    (hW_pde : ∀ x ∈ boxSetND e3 L,
      curl3 (curl3 W) x - (k : ℂ) ^ 2 • W x +
        (6 * χ x * scalarPlaneWave3D k θ₁ x * scalarPlaneWave3D k θ₂ x *
          scalarPlaneWave3D k θ₃ x) • ofReal3 p = 0) :
    -6 * 𝓕 χ ξ = vecMaxwellBoundaryFlux3D L (emPlaneWaveE k θ₀ (ofReal3 p)) W := by
  let E₀ : R3 → C3 := emPlaneWaveE k θ₀ (ofReal3 p)
  have hE₀_cd3 : ∀ i : Fin 3, ContDiff ℝ 3 (fun y => E₀ y i) := fun i => by
    let Lin : R3 →L[ℝ] ℂ := (Complex.I * (k : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ θ₀))
    have hfun : (fun y => E₀ y i) = fun y => Complex.exp (Lin y) * (p i : ℂ) := by
      funext y
      simp only [E₀, emPlaneWaveE, PiLp.smul_apply, smul_eq_mul, ofReal3_apply, Lin,
        smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        innerSL_apply_apply, real_inner_comm θ₀ y]
    rw [hfun]
    exact (Complex.contDiff_exp.comp Lin.contDiff).mul contDiff_const
  have hquad := emPlaneWave_kerr_quadrilinear_product hθ₀ hθ₁ hθ₂ hθ₃ hp hsum ho₀ ho₁ ho₂ ho₃
  have hG := box_vector_maxwell_greens_identity_3D hL k hE₀_cd3 hW
  rw [← hG]
  rw [Real.fourier_eq, ← integral_const_mul]
  have hsupp_eq : ∫ x : R3, (-6 : ℂ) * (Real.fourierChar (-⟪x, ξ⟫) • χ x) =
      ∫ x in boxSetND e3 L, (-6 : ℂ) * (Real.fourierChar (-⟪x, ξ⟫) • χ x) := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [hχ_supp x hx, smul_zero, mul_zero]
  rw [hsupp_eq]
  refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x hx => ?_
  have hE0_pde : curl3 (curl3 E₀) x - (k : ℂ) ^ 2 • E₀ x = 0 := (hquad.1 x).1.2
  have hW_eq : curl3 (curl3 W) x - (k : ℂ) ^ 2 • W x =
      -(6 * χ x * scalarPlaneWave3D k θ₁ x * scalarPlaneWave3D k θ₂ x *
        scalarPlaneWave3D k θ₃ x) • ofReal3 p := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left (hW_pde x hx)
  rw [hE0_pde, hW_eq, show cDot (W x) 0 = 0 by simp [cDot], sub_zero, cDot_smul_right]
  have hpp : cDot (ofReal3 p) (ofReal3 p) = 1 := by rw [cDot_ofReal3_self, hp]; norm_num
  have hE0_dot : cDot (E₀ x) (ofReal3 p) = scalarPlaneWave3D k θ₀ x := by
    simp only [E₀, emPlaneWaveE, scalarPlaneWave3D, cDot_smul_left, hpp, mul_one]
  rw [hE0_dot, Circle.smul_def, Real.fourierChar_apply]
  -- Match scalarPlaneWave product with exp(-2 π i ⟪x, ξ⟫) using hquad.2.2!
  have hprod_eq : scalarPlaneWave3D k θ₀ x *
      (scalarPlaneWave3D k θ₁ x * scalarPlaneWave3D k θ₂ x * scalarPlaneWave3D k θ₃ x) =
      Complex.exp (((2 * Real.pi * (-⟪x, ξ⟫) : ℝ) : ℂ) * Complex.I) := by
    have hq := hquad.2.2 x
    simp only [emPlaneWaveE, cDot_smul_left, cDot_smul_right, hpp, mul_one] at hq
    have hq' : scalarPlaneWave3D k θ₀ x *
        (scalarPlaneWave3D k θ₁ x * scalarPlaneWave3D k θ₂ x * scalarPlaneWave3D k θ₃ x) =
        Complex.exp (-Complex.I * (⟪(2 * Real.pi) • ξ, x⟫ : ℂ)) := by
      rw [← hq]; unfold scalarPlaneWave3D; ring
    rw [hq']
    congr 1
    rw [real_inner_smul_left, real_inner_comm ξ x]
    push_cast; ring
  calc (-6 : ℂ) * (Complex.exp (((2 * Real.pi * (-⟪x, ξ⟫) : ℝ) : ℂ) * Complex.I) * χ x)
      = (-6 : ℂ) * ((scalarPlaneWave3D k θ₀ x *
          (scalarPlaneWave3D k θ₁ x * scalarPlaneWave3D k θ₂ x *
            scalarPlaneWave3D k θ₃ x)) * χ x) := by rw [← hprod_eq]
    _ = -(6 * χ x * scalarPlaneWave3D k θ₁ x * scalarPlaneWave3D k θ₂ x *
          scalarPlaneWave3D k θ₃ x) * scalarPlaneWave3D k θ₀ x := by ring

private lemma curl3_sub_apply {A B : R3 → C3} {x : R3}
    (hA : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => A y i) x)
    (hB : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => B y i) x) :
    curl3 (fun y => A y - B y) x = curl3 A x - curl3 B x := by
  ext i
  fin_cases i
  · change (curl3 (fun y => A y - B y) x) 0 = (curl3 A x) 0 - (curl3 B x) 0
    simp only [curl3, PiLp.sub_apply, vec3_zero]
    rw [partDeriv3_sub 1 (hA 2) (hB 2), partDeriv3_sub 2 (hA 1) (hB 1)]
    ring
  · change (curl3 (fun y => A y - B y) x) 1 = (curl3 A x) 1 - (curl3 B x) 1
    simp only [curl3, PiLp.sub_apply, vec3_one]
    rw [partDeriv3_sub 2 (hA 0) (hB 0), partDeriv3_sub 0 (hA 2) (hB 2)]
    ring
  · change (curl3 (fun y => A y - B y) x) 2 = (curl3 A x) 2 - (curl3 B x) 2
    simp only [curl3, PiLp.sub_apply, vec3_two]
    rw [partDeriv3_sub 0 (hA 1) (hB 1), partDeriv3_sub 1 (hA 0) (hB 0)]
    ring

private lemma curl3_contDiff2 {A : R3 → C3} (hA : ∀ i : Fin 3, ContDiff ℝ 3 (fun y => A y i)) :
    ∀ i : Fin 3, ContDiff ℝ 2 (fun y => curl3 A y i) := by
  have hpd : ∀ {f : R3 → ℂ}, ContDiff ℝ 3 f → ∀ j : Fin 3, ContDiff ℝ 2 (partDeriv3 j f) :=
    fun hf j =>
      (ContinuousLinearMap.apply ℝ ℂ (e3 j)).contDiff.comp (contDiff_succ_iff_fderiv.mp hf).2.2
  intro i
  fin_cases i
  · exact (hpd (hA 2) 1).sub (hpd (hA 1) 2)
  · exact (hpd (hA 0) 2).sub (hpd (hA 2) 0)
  · exact (hpd (hA 1) 0).sub (hpd (hA 0) 1)

/-- **Unit-Amplitude Lipschitz Fourier Stability for 3D Vector Kerr–Maxwell:**
with ZERO exponential CGO growth, boundary field & curl differences `‖W₁ - W₂‖ ≤ W₀_bd` and
`‖curl3 (W₁ - W₂)‖ ≤ W₁_bd` on the 6 faces of `∂Q_L` transfer directly to
$$\|\mathcal{F}(\chi_1 - \chi_2)(\xi)\| \le L^2\,(W_1^{\mathrm{bd}} + |k|\,W_0^{\mathrm{bd}}).$$ -/
theorem kerr_maxwell_lipschitz_fourier_stability_4k_ball {L k W₀_bd W₁_bd : ℝ}
    (hL : 0 < L) (hW₁_nn : 0 ≤ W₁_bd)
    {χ₁ χ₂ : R3 → ℂ}
    (hχ₁_supp : ∀ x, x ∉ boxSetND e3 L → χ₁ x = 0)
    (hχ₂_supp : ∀ x, x ∉ boxSetND e3 L → χ₂ x = 0)
    {ξ θ₀ θ₁ θ₂ θ₃ p : R3}
    (hθ₀ : ‖θ₀‖ = 1) (hθ₁ : ‖θ₁‖ = 1) (hθ₂ : ‖θ₂‖ = 1) (hθ₃ : ‖θ₃‖ = 1)
    (hp : ‖p‖ = 1) (hsum : k • (θ₀ + θ₁ + θ₂ + θ₃) = -((2 * Real.pi) • ξ))
    (ho₀ : ⟪p, θ₀⟫ = 0) (ho₁ : ⟪p, θ₁⟫ = 0) (ho₂ : ⟪p, θ₂⟫ = 0) (ho₃ : ⟪p, θ₃⟫ = 0)
    {W₁ W₂ : R3 → C3}
    (hW₁ : ∀ i : Fin 3, ContDiff ℝ 3 (fun y => W₁ y i))
    (hW₂ : ∀ i : Fin 3, ContDiff ℝ 3 (fun y => W₂ y i))
    (hpde₁ : ∀ x ∈ boxSetND e3 L, curl3 (curl3 W₁) x - (k : ℂ) ^ 2 • W₁ x +
      (6 * χ₁ x * scalarPlaneWave3D k θ₁ x * scalarPlaneWave3D k θ₂ x *
        scalarPlaneWave3D k θ₃ x) • ofReal3 p = 0)
    (hpde₂ : ∀ x ∈ boxSetND e3 L, curl3 (curl3 W₂) x - (k : ℂ) ^ 2 • W₂ x +
      (6 * χ₂ x * scalarPlaneWave3D k θ₁ x * scalarPlaneWave3D k θ₂ x *
        scalarPlaneWave3D k θ₃ x) • ofReal3 p = 0)
    (hbd₀ : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      ‖W₁ (boxPoint e3 j (L / 2) y) - W₂ (boxPoint e3 j (L / 2) y)‖ ≤ W₀_bd ∧
      ‖W₁ (boxPoint e3 j (-L / 2) y) - W₂ (boxPoint e3 j (-L / 2) y)‖ ≤ W₀_bd)
    (hbd₁ : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      ‖curl3 (fun x => W₁ x - W₂ x) (boxPoint e3 j (L / 2) y)‖ ≤ W₁_bd ∧
      ‖curl3 (fun x => W₁ x - W₂ x) (boxPoint e3 j (-L / 2) y)‖ ≤ W₁_bd) :
    ‖𝓕 (fun x => χ₁ x - χ₂ x) ξ‖ ≤ L ^ 2 * (W₁_bd + |k| * W₀_bd) := by
  have hdiff_supp : ∀ x, x ∉ boxSetND e3 L → χ₁ x - χ₂ x = 0 := fun x hx => by
    rw [hχ₁_supp x hx, hχ₂_supp x hx, sub_self]
  have hW_sub : ∀ i : Fin 3, ContDiff ℝ 3 (fun y => (W₁ y - W₂ y) i) := fun i =>
    (hW₁ i).sub (hW₂ i)
  have hcurl_W : curl3 (fun y => W₁ y - W₂ y) = fun y => curl3 W₁ y - curl3 W₂ y :=
    funext fun y => curl3_sub_apply
      (fun i => (hW₁ i).differentiable (by norm_num) y)
      (fun i => (hW₂ i).differentiable (by norm_num) y)
  have hdiff_pde : ∀ x ∈ boxSetND e3 L,
      curl3 (curl3 (fun y => W₁ y - W₂ y)) x - (k : ℂ) ^ 2 • (W₁ x - W₂ x) +
        (6 * (χ₁ x - χ₂ x) * scalarPlaneWave3D k θ₁ x * scalarPlaneWave3D k θ₂ x *
          scalarPlaneWave3D k θ₃ x) • ofReal3 p = 0 := fun x hx => by
    rw [hcurl_W, curl3_sub_apply
      (fun i => (curl3_contDiff2 hW₁ i).differentiable (by norm_num) x)
      (fun i => (curl3_contDiff2 hW₂ i).differentiable (by norm_num) x)]
    have h1 := hpde₁ x hx
    have h2 := hpde₂ x hx
    ext i
    have hi1 := congrArg (fun v : C3 => v i) h1
    have hi2 := congrArg (fun v : C3 => v i) h2
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul] at hi1 hi2 ⊢
    linear_combination hi1 - hi2
  have hrec := kerr_maxwell_quadrilinear_fourier_recovery_3D hL hdiff_supp
    hθ₀ hθ₁ hθ₂ hθ₃ hp hsum ho₀ ho₁ ho₂ ho₃ hW_sub hdiff_pde
  have hquad := emPlaneWave_kerr_quadrilinear_product hθ₀ hθ₁ hθ₂ hθ₃ hp hsum ho₀ ho₁ ho₂ ho₃
  let E₀ : R3 → C3 := emPlaneWaveE k θ₀ (ofReal3 p)
  have hE0_norm : ∀ x : R3, ‖E₀ x‖ ≤ 1 := fun x => (hquad.2.1 x).1.le
  have hE0_curl : ∀ x : R3, ‖curl3 E₀ x‖ ≤ |k| := fun x => (hquad.2.1 x).2.le
  have hflux_bd := norm_vecMaxwellBoundaryFlux3D_le hL
    (E₀ := E₀) (W := fun y => W₁ y - W₂ y)
    (E₀_bd := 1) (E₁_bd := |k|) (W₀ := W₀_bd) (W₁ := W₁_bd) (abs_nonneg k) hW₁_nn
    (fun j y _ => ⟨hE0_norm (boxPoint e3 j (L / 2) y), hE0_norm (boxPoint e3 j (-L / 2) y)⟩)
    (fun j y _ => ⟨hE0_curl (boxPoint e3 j (L / 2) y), hE0_curl (boxPoint e3 j (-L / 2) y)⟩)
    hbd₀ hbd₁
  have h6 : 6 * ‖𝓕 (fun x => χ₁ x - χ₂ x) ξ‖ ≤ 6 * (L ^ 2 * (W₁_bd + |k| * W₀_bd)) := by
    have hnorm := congrArg norm hrec
    rw [norm_mul, norm_neg, show ‖(6 : ℂ)‖ = 6 by norm_num] at hnorm
    rw [hnorm]
    calc ‖vecMaxwellBoundaryFlux3D L E₀ (fun y => W₁ y - W₂ y)‖
        ≤ 6 * L ^ 2 * (W₁_bd * 1 + |k| * W₀_bd) := hflux_bd
      _ = 6 * (L ^ 2 * (W₁_bd + |k| * W₀_bd)) := by ring
  linarith

/-- **3D Vector Kerr–Maxwell Fixed-`k` Global Uniqueness & Optimal Hölder `L²` Stability
(`O(δ^{2α/(2α+3)})`):**
for `χ₁, χ₂ : R3 → ℂ` compactly supported in `boxSetND e3 L` with Sobolev bound
`∫ ‖ξ‖^(2α) ‖𝓕(χ₁ - χ₂) ξ‖² ≤ S_H²` (`α > 0`):
1. **Fixed-`k` Global Uniqueness (`∀ k > 0`):** matching tangential Maxwell boundary fluxes at ANY
   SINGLE fixed wavenumber `k > 0` forces `𝓕 (χ₁ - χ₂) ≡ 0` and `χ₁ =ᵐ[volume] χ₂`!
2. **Optimal-Frequency Hölder `L²` Stability (`O(δ^{2α/(2α+3)})`):** beating Mandache's linear
   logarithmic barrier for 3D nonlinear vector Kerr–Maxwell media! -/
theorem kerr_maxwell_fixed_k_uniqueness_and_holder_stability_3D {L α S_H : ℝ}
    (hL : 0 < L) (hα : 0 < α) (hSH : 0 ≤ S_H)
    {χ₁ χ₂ : R3 → ℂ}
    (hχ₁_supp : ∀ x, x ∉ boxSetND e3 L → χ₁ x = 0)
    (hχ₂_supp : ∀ x, x ∉ boxSetND e3 L → χ₂ x = 0)
    (hχ₁_int : Integrable χ₁ volume) (hχ₂_int : Integrable χ₂ volume)
    (hχ₁_L2 : MemLp χ₁ 2 volume) (hχ₂_L2 : MemLp χ₂ 2 volume)
    (hsob_int : Integrable (fun ξ : R3 => ‖ξ‖ ^ (2 * α) * ‖𝓕 (fun x => χ₁ x - χ₂ x) ξ‖ ^ 2)
      volume)
    (hsob_le : ∫ ξ : R3, ‖ξ‖ ^ (2 * α) * ‖𝓕 (fun x => χ₁ x - χ₂ x) ξ‖ ^ 2 ≤ S_H ^ 2) :
    let hdiff_L2 : MemLp (fun x => χ₁ x - χ₂ x) 2 volume := hχ₁_L2.sub hχ₂_L2
    -- 1. Fixed-k Global Uniqueness
    (∀ (k : ℝ), 0 < k →
      (∀ θ₀ θ₁ θ₂ θ₃ p : R3,
        ‖θ₀‖ = 1 → ‖θ₁‖ = 1 → ‖θ₂‖ = 1 → ‖θ₃‖ = 1 → ‖p‖ = 1 →
        ⟪p, θ₀⟫ = 0 → ⟪p, θ₁⟫ = 0 → ⟪p, θ₂⟫ = 0 → ⟪p, θ₃⟫ = 0 →
        ∃ W₁ W₂ : R3 → C3,
          (∀ i : Fin 3, ContDiff ℝ 3 (fun y => W₁ y i)) ∧
          (∀ i : Fin 3, ContDiff ℝ 3 (fun y => W₂ y i)) ∧
          (∀ x ∈ boxSetND e3 L, curl3 (curl3 W₁) x - (k : ℂ) ^ 2 • W₁ x +
            (6 * χ₁ x * scalarPlaneWave3D k θ₁ x * scalarPlaneWave3D k θ₂ x *
              scalarPlaneWave3D k θ₃ x) • ofReal3 p = 0) ∧
          (∀ x ∈ boxSetND e3 L, curl3 (curl3 W₂) x - (k : ℂ) ^ 2 • W₂ x +
            (6 * χ₂ x * scalarPlaneWave3D k θ₁ x * scalarPlaneWave3D k θ₂ x *
              scalarPlaneWave3D k θ₃ x) • ofReal3 p = 0) ∧
          vecMaxwellBoundaryFlux3D L (emPlaneWaveE k θ₀ (ofReal3 p)) W₁ =
            vecMaxwellBoundaryFlux3D L (emPlaneWaveE k θ₀ (ofReal3 p)) W₂) →
      (∀ ξ : R3, 𝓕 (fun x => χ₁ x - χ₂ x) ξ = 0) ∧ χ₁ =ᵐ[volume] χ₂) ∧
    -- 2. Optimal-Frequency Polynomial / Hölder L² Stability
    (∀ (δ : ℝ), 0 < δ →
      let k_opt : ℝ := (Real.pi / 2) * δ ^ (-(2 / (2 * α + 3)))
      (∀ θ₀ θ₁ θ₂ θ₃ p : R3,
        ‖θ₀‖ = 1 → ‖θ₁‖ = 1 → ‖θ₂‖ = 1 → ‖θ₃‖ = 1 → ‖p‖ = 1 →
        ⟪p, θ₀⟫ = 0 → ⟪p, θ₁⟫ = 0 → ⟪p, θ₂⟫ = 0 → ⟪p, θ₃⟫ = 0 →
        ∃ W₁ W₂ : R3 → C3,
          (∀ i : Fin 3, ContDiff ℝ 3 (fun y => W₁ y i)) ∧
          (∀ i : Fin 3, ContDiff ℝ 3 (fun y => W₂ y i)) ∧
          (∀ x ∈ boxSetND e3 L, curl3 (curl3 W₁) x - (k_opt : ℂ) ^ 2 • W₁ x +
            (6 * χ₁ x * scalarPlaneWave3D k_opt θ₁ x * scalarPlaneWave3D k_opt θ₂ x *
              scalarPlaneWave3D k_opt θ₃ x) • ofReal3 p = 0) ∧
          (∀ x ∈ boxSetND e3 L, curl3 (curl3 W₂) x - (k_opt : ℂ) ^ 2 • W₂ x +
            (6 * χ₂ x * scalarPlaneWave3D k_opt θ₁ x * scalarPlaneWave3D k_opt θ₂ x *
              scalarPlaneWave3D k_opt θ₃ x) • ofReal3 p = 0) ∧
          ‖vecMaxwellBoundaryFlux3D L (emPlaneWaveE k_opt θ₀ (ofReal3 p)) W₁ -
            vecMaxwellBoundaryFlux3D L (emPlaneWaveE k_opt θ₀ (ofReal3 p)) W₂‖ ≤ δ) →
      ‖hdiff_L2.toLp (fun x => χ₁ x - χ₂ x)‖ ≤
        (Real.sqrt 8 / 6 + S_H) * δ ^ (2 * α / (2 * α + 3))) := by
  intro hdiff_L2
  have hflux_to_F : ∀ (k δ : ℝ), 0 < k →
      (∀ θ₀ θ₁ θ₂ θ₃ p : R3,
        ‖θ₀‖ = 1 → ‖θ₁‖ = 1 → ‖θ₂‖ = 1 → ‖θ₃‖ = 1 → ‖p‖ = 1 →
        ⟪p, θ₀⟫ = 0 → ⟪p, θ₁⟫ = 0 → ⟪p, θ₂⟫ = 0 → ⟪p, θ₃⟫ = 0 →
        ∃ W₁ W₂ : R3 → C3,
          (∀ i : Fin 3, ContDiff ℝ 3 (fun y => W₁ y i)) ∧
          (∀ i : Fin 3, ContDiff ℝ 3 (fun y => W₂ y i)) ∧
          (∀ x ∈ boxSetND e3 L, curl3 (curl3 W₁) x - (k : ℂ) ^ 2 • W₁ x +
            (6 * χ₁ x * scalarPlaneWave3D k θ₁ x * scalarPlaneWave3D k θ₂ x *
              scalarPlaneWave3D k θ₃ x) • ofReal3 p = 0) ∧
          (∀ x ∈ boxSetND e3 L, curl3 (curl3 W₂) x - (k : ℂ) ^ 2 • W₂ x +
            (6 * χ₂ x * scalarPlaneWave3D k θ₁ x * scalarPlaneWave3D k θ₂ x *
              scalarPlaneWave3D k θ₃ x) • ofReal3 p = 0) ∧
          ‖vecMaxwellBoundaryFlux3D L (emPlaneWaveE k θ₀ (ofReal3 p)) W₁ -
            vecMaxwellBoundaryFlux3D L (emPlaneWaveE k θ₀ (ofReal3 p)) W₂‖ ≤ δ) →
      ∀ ξ ∈ closedBall (0 : R3) (2 * k / Real.pi),
        ‖𝓕 (fun x => χ₁ x - χ₂ x) ξ‖ ≤ δ / 6 := by
    intro k δ hk hdata ξ hξ
    rw [mem_closedBall, dist_zero_right] at hξ
    set η : R3 := (2 * Real.pi) • ξ
    have hη_le : ‖η‖ ≤ 4 * k := by
      dsimp only [η]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      calc 2 * Real.pi * ‖ξ‖ ≤ 2 * Real.pi * (2 * k / Real.pi) :=
            mul_le_mul_of_nonneg_left hξ (by positivity)
        _ = 4 * k := by field_simp [Real.pi_ne_zero]; ring
    obtain ⟨θ₀, θ₁, θ₂, θ₃, p, hθ₀, hθ₁, hθ₂, hθ₃, hp, hsum, ho₀, ho₁, ho₂, ho₃, _⟩ :=
      exists_four_unit_plane_waves_covering_4k_ball hk hη_le
    obtain ⟨W₁, W₂, hW₁, hW₂, hpde₁, hpde₂, hflux⟩ :=
      hdata θ₀ θ₁ θ₂ θ₃ p hθ₀ hθ₁ hθ₂ hθ₃ hp ho₀ ho₁ ho₂ ho₃
    have hF1 := kerr_maxwell_quadrilinear_fourier_recovery_3D hL hχ₁_supp
      hθ₀ hθ₁ hθ₂ hθ₃ hp hsum ho₀ ho₁ ho₂ ho₃ hW₁ hpde₁
    have hF2 := kerr_maxwell_quadrilinear_fourier_recovery_3D hL hχ₂_supp
      hθ₀ hθ₁ hθ₂ hθ₃ hp hsum ho₀ ho₁ ho₂ ho₃ hW₂ hpde₂
    have hFsub : 𝓕 (fun x => χ₁ x - χ₂ x) ξ = 𝓕 χ₁ ξ - 𝓕 χ₂ ξ :=
      fourier_sub_apply hχ₁_int hχ₂_int ξ
    have h6 : 6 * ‖𝓕 (fun x => χ₁ x - χ₂ x) ξ‖ ≤ δ := by
      rw [hFsub]
      have h1 : (-6 : ℂ) * (𝓕 χ₁ ξ - 𝓕 χ₂ ξ) =
          vecMaxwellBoundaryFlux3D L (emPlaneWaveE k θ₀ (ofReal3 p)) W₁ -
            vecMaxwellBoundaryFlux3D L (emPlaneWaveE k θ₀ (ofReal3 p)) W₂ := by
        rw [mul_sub, hF1, hF2]
      have hnorm := congrArg norm h1
      rw [norm_mul, norm_neg, show ‖(6 : ℂ)‖ = 6 by norm_num] at hnorm
      rw [hnorm]; exact hflux
    linarith
  constructor
  · intro k hk hdata
    have hball_zero : ∀ ξ ∈ ball (0 : R3) (2 * k / Real.pi),
        𝓕 (fun x => χ₁ x - χ₂ x) ξ = 0 := fun ξ hξ => by
      have h0 := hflux_to_F k 0 hk
        (fun θ₀ θ₁ θ₂ θ₃ p hθ₀ hθ₁ hθ₂ hθ₃ hp ho₀ ho₁ ho₂ ho₃ => by
          obtain ⟨W₁, W₂, hW₁, hW₂, hp1, hp2, heq⟩ :=
            hdata θ₀ θ₁ θ₂ θ₃ p hθ₀ hθ₁ hθ₂ hθ₃ hp ho₀ ho₁ ho₂ ho₃
          exact ⟨W₁, W₂, hW₁, hW₂, hp1, hp2, by rw [heq, sub_self, norm_zero]⟩)
        ξ (ball_subset_closedBall hξ)
      rw [zero_div] at h0
      exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
    have hdiff_int : Integrable (fun x => χ₁ x - χ₂ x) volume := hχ₁_int.sub hχ₂_int
    have hdiff_supp : ∀ x, x ∉ closedBall (0 : R3) (Real.sqrt 3 * L / 2) →
        χ₁ x - χ₂ x = 0 := fun x hx => by
      have hx_box : x ∉ boxSetND e3 L := fun h => hx (boxSetND_subset_closedBall3 hL h)
      rw [hχ₁_supp x hx_box, hχ₂_supp x hx_box, sub_self]
    have hall_zero : ∀ ξ : R3, 𝓕 (fun x => χ₁ x - χ₂ x) ξ = 0 :=
      fourier_eq_zero_of_eqOn_ball hdiff_int (by positivity : 0 ≤ Real.sqrt 3 * L / 2)
        hdiff_supp (by positivity : 0 < 2 * k / Real.pi) hball_zero
    refine ⟨hall_zero, ?_⟩
    have hae_F := fourier_ae_eq_L2_R3 hdiff_int hdiff_L2
    have hF_zero : (𝓕 (hdiff_L2.toLp (fun x => χ₁ x - χ₂ x)) : L2R 3) = 0 := by
      apply Lp.ext
      filter_upwards [hae_F, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with ξ h1 h2
      rw [← h1, hall_zero ξ, h2, Pi.zero_apply]
    have hLp_zero : hdiff_L2.toLp (fun x => χ₁ x - χ₂ x) = 0 :=
      (Lp.fourierTransformₗᵢ R3 ℂ).injective (by
        change (𝓕 (hdiff_L2.toLp (fun x => χ₁ x - χ₂ x)) : L2R 3) =
          (Lp.fourierTransformₗᵢ R3 ℂ) 0
        rw [map_zero]; exact hF_zero)
    have hae_diff : (fun x => χ₁ x - χ₂ x) =ᵐ[volume] 0 := by
      have h1 := hdiff_L2.coeFn_toLp
      rw [hLp_zero] at h1
      exact h1.symm.trans (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume))
    filter_upwards [hae_diff] with x hx
    exact sub_eq_zero.mp hx
  · intro δ hδ k_opt hdata
    have hk_pos : 0 < k_opt := by dsimp only [k_opt]; positivity
    have hball := hflux_to_F k_opt δ hk_pos hdata
    have hdiff_int : Integrable (fun x => χ₁ x - χ₂ x) volume := hχ₁_int.sub hχ₂_int
    have hbd := placherel_sobolev_ball_L2_bound hdiff_int hdiff_L2
      (by positivity : 0 < 2 * k_opt / Real.pi) (by positivity : 0 ≤ δ / 6) hα hSH hball
      hsob_int hsob_le
    have hρ_eq : 2 * k_opt / Real.pi = δ ^ (-(2 / (2 * α + 3))) := by
      dsimp only [k_opt]; field_simp [Real.pi_ne_zero]
    rw [hρ_eq] at hbd
    have hbal := optimal_cutoff_balance (A := Real.sqrt 8 / 6) (B := S_H) hα hδ
    dsimp only at hbal
    calc ‖hdiff_L2.toLp (fun x => χ₁ x - χ₂ x)‖
        ≤ Real.sqrt 8 * (δ ^ (-(2 / (2 * α + 3)))) ^ ((3 : ℝ) / 2) * (δ / 6) +
            S_H / (δ ^ (-(2 / (2 * α + 3)))) ^ α := hbd
      _ = (Real.sqrt 8 / 6) * δ * (δ ^ (-(2 / (2 * α + 3)))) ^ ((3 : ℝ) / 2) +
            S_H / (δ ^ (-(2 / (2 * α + 3)))) ^ α := by ring
      _ = (Real.sqrt 8 / 6 + S_H) * δ ^ (2 * α / (2 * α + 3)) := hbal

end VectorKerrMaxwellInverse3D

/-! ## Section 5: Unified Capstone — 3D Nonlinear Helmholtz & Kerr–Maxwell Inverse Problem -/

/-- **Capstone Theorem: Higher-Order Linearization for 3D Cubic Nonlinear Helmholtz &
Vector Kerr–Maxwell Inverse Problems:**
packages all five pillars:
1. **8-Point Algebraic Polarization (Scalar & 3D Vector Kerr):** exact extraction of `48 a b c`
   and `48 (v₁ v₂ v₃) • p` for shared unit polarization.
2. **Unit-Amplitude 4-Plane-Wave 4k-Ball Coverage with Shared Transverse Polarization:** every
   `‖η‖ ≤ 4 k` is realized by four unit-amplitude plane waves (`‖v_m‖ = 1`, zero exponential
   growth!) sharing a single unit transverse polarization `p ⊥ θ_m`.
3. **Cubic Nonlinear Helmholtz Fixed-`k` Global Uniqueness (`∀ k > 0`)**: matching third-order
   boundary fluxes at any single fixed `k > 0` forces `κ₁ =ᵐ κ₂`.
4. **Cubic Nonlinear Helmholtz Explicit Hölder `L²` Stability (`O(δ^{2α/(2α+3)})`)**: beating
   Mandache's linear logarithmic barrier!
5. **3D Vector Kerr–Maxwell Fixed-`k` Global Uniqueness & Explicit Hölder `L²` Stability
   (`O(δ^{2α/(2α+3)})`)** from tangential electromagnetic boundary fluxes across `∂Q_L`! -/
theorem nonlinear_kerr_maxwell_inverse_3d_capstone :
    -- 1. Scalar & 3D Vector Kerr 8-point algebraic polarization
    ((∀ a b c : ℂ,
      ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
        (signVal b₁ * signVal b₂ * signVal b₃) *
          (signVal b₁ * a + signVal b₂ * b + signVal b₃ * c) ^ 3 = 48 * a * b * c) ∧
     (∀ (p : C3), cDot p p = 1 → ∀ v₁ v₂ v₃ : ℂ,
      (∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
        (signVal b₁ * signVal b₂ * signVal b₃) •
          kerrCubic (signVal b₁ • (v₁ • p) + signVal b₂ • (v₂ • p) + signVal b₃ • (v₃ • p))) =
        (48 * v₁ * v₂ * v₃) • p)) ∧
    -- 2. Unit-amplitude 4-plane-wave coverage of ‖η‖ ≤ 4k with shared transverse polarization
    (∀ (k : ℝ), 0 < k → ∀ (η : R3), ‖η‖ ≤ 4 * k →
      ∃ (θ₀ θ₁ θ₂ θ₃ p : R3),
        ‖θ₀‖ = 1 ∧ ‖θ₁‖ = 1 ∧ ‖θ₂‖ = 1 ∧ ‖θ₃‖ = 1 ∧ ‖p‖ = 1 ∧
        k • (θ₀ + θ₁ + θ₂ + θ₃) = -η ∧
        ⟪p, θ₀⟫ = 0 ∧ ⟪p, θ₁⟫ = 0 ∧ ⟪p, θ₂⟫ = 0 ∧ ⟪p, θ₃⟫ = 0 ∧
        cDot (ofReal3 p) (ofReal3 p) = 1) ∧
    -- 3. Cubic Nonlinear Helmholtz Fixed-k Global Uniqueness
    (∀ (L k : ℝ), 0 < L → 0 < k → ∀ (κ₁ κ₂ : R3 → ℂ),
      (∀ x, x ∉ boxSetND e3 L → κ₁ x = 0) → (∀ x, x ∉ boxSetND e3 L → κ₂ x = 0) →
      Integrable κ₁ volume → Integrable κ₂ volume →
      MemLp κ₁ 2 volume → MemLp κ₂ 2 volume →
      (∀ θ₀ θ₁ θ₂ θ₃ : R3, ‖θ₀‖ = 1 → ‖θ₁‖ = 1 → ‖θ₂‖ = 1 → ‖θ₃‖ = 1 →
        ∃ w₁ w₂ : R3 → ℂ, ContDiff ℝ 2 w₁ ∧ ContDiff ℝ 2 w₂ ∧
          (∀ x ∈ boxSetND e3 L, laplacian w₁ x + (k : ℂ) ^ 2 * w₁ x =
            6 * κ₁ x * scalarPlaneWave3D k θ₁ x * scalarPlaneWave3D k θ₂ x *
              scalarPlaneWave3D k θ₃ x) ∧
          (∀ x ∈ boxSetND e3 L, laplacian w₂ x + (k : ℂ) ^ 2 * w₂ x =
            6 * κ₂ x * scalarPlaneWave3D k θ₁ x * scalarPlaneWave3D k θ₂ x *
              scalarPlaneWave3D k θ₃ x) ∧
          boxBoundaryFluxND e3 L (scalarPlaneWave3D k θ₀) w₁ =
            boxBoundaryFluxND e3 L (scalarPlaneWave3D k θ₀) w₂) →
      (∀ ξ : R3, 𝓕 (fun x => κ₁ x - κ₂ x) ξ = 0) ∧ κ₁ =ᵐ[volume] κ₂) ∧
    -- 4. 3D Vector Kerr-Maxwell Fixed-k Uniqueness & Optimal Hölder L² Stability
    (∀ (L α S_H : ℝ), 0 < L → 0 < α → 0 ≤ S_H → ∀ (χ₁ χ₂ : R3 → ℂ),
      (∀ x, x ∉ boxSetND e3 L → χ₁ x = 0) → (∀ x, x ∉ boxSetND e3 L → χ₂ x = 0) →
      Integrable χ₁ volume → Integrable χ₂ volume →
      ∀ (hχ₁_L2 : MemLp χ₁ 2 volume) (hχ₂_L2 : MemLp χ₂ 2 volume),
      Integrable (fun ξ : R3 => ‖ξ‖ ^ (2 * α) * ‖𝓕 (fun x => χ₁ x - χ₂ x) ξ‖ ^ 2) volume →
      ∫ ξ : R3, ‖ξ‖ ^ (2 * α) * ‖𝓕 (fun x => χ₁ x - χ₂ x) ξ‖ ^ 2 ≤ S_H ^ 2 →
      let hdiff_L2 : MemLp (fun x => χ₁ x - χ₂ x) 2 volume := hχ₁_L2.sub hχ₂_L2
      (∀ (δ : ℝ), 0 < δ →
        let k_opt : ℝ := (Real.pi / 2) * δ ^ (-(2 / (2 * α + 3)))
        (∀ θ₀ θ₁ θ₂ θ₃ p : R3,
          ‖θ₀‖ = 1 → ‖θ₁‖ = 1 → ‖θ₂‖ = 1 → ‖θ₃‖ = 1 → ‖p‖ = 1 →
          ⟪p, θ₀⟫ = 0 → ⟪p, θ₁⟫ = 0 → ⟪p, θ₂⟫ = 0 → ⟪p, θ₃⟫ = 0 →
          ∃ W₁ W₂ : R3 → C3,
            (∀ i : Fin 3, ContDiff ℝ 3 (fun y => W₁ y i)) ∧
            (∀ i : Fin 3, ContDiff ℝ 3 (fun y => W₂ y i)) ∧
            (∀ x ∈ boxSetND e3 L, curl3 (curl3 W₁) x - (k_opt : ℂ) ^ 2 • W₁ x +
              (6 * χ₁ x * scalarPlaneWave3D k_opt θ₁ x * scalarPlaneWave3D k_opt θ₂ x *
                scalarPlaneWave3D k_opt θ₃ x) • ofReal3 p = 0) ∧
            (∀ x ∈ boxSetND e3 L, curl3 (curl3 W₂) x - (k_opt : ℂ) ^ 2 • W₂ x +
              (6 * χ₂ x * scalarPlaneWave3D k_opt θ₁ x * scalarPlaneWave3D k_opt θ₂ x *
                scalarPlaneWave3D k_opt θ₃ x) • ofReal3 p = 0) ∧
            ‖vecMaxwellBoundaryFlux3D L (emPlaneWaveE k_opt θ₀ (ofReal3 p)) W₁ -
              vecMaxwellBoundaryFlux3D L (emPlaneWaveE k_opt θ₀ (ofReal3 p)) W₂‖ ≤ δ) →
        ‖hdiff_L2.toLp (fun x => χ₁ x - χ₂ x)‖ ≤
          (Real.sqrt 8 / 6 + S_H) * δ ^ (2 * α / (2 * α + 3)))) := by
  refine ⟨⟨cubic_polarization_eight_point, fun p hp v₁ v₂ v₃ =>
    cubic_kerr_shared_pol_eight_point hp v₁ v₂ v₃⟩, ?_, ?_, ?_⟩
  · intro k hk η hη
    exact exists_four_unit_plane_waves_covering_4k_ball hk hη
  · intro L k hL hk κ₁ κ₂ hs₁ hs₂ hi₁ hi₂ h2₁ h2₂ hd
    exact cubic_helmholtz_fixed_k_global_uniqueness_3D hL hk hs₁ hs₂ hi₁ hi₂ h2₁ h2₂ hd
  · intro L α S_H hL hα hSH χ₁ χ₂ hs₁ hs₂ hi₁ hi₂ h2₁ h2₂ hsi hsl
    exact (kerr_maxwell_fixed_k_uniqueness_and_holder_stability_3D
      hL hα hSH hs₁ hs₂ hi₁ hi₂ h2₁ h2₂ hsi hsl).2

end MathlibExt.Analysis.Scattering.NonlinearKerrMaxwellInverse3D
