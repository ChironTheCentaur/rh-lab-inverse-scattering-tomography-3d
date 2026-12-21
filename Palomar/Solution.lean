/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/

module

public import Mathlib
public import InverseScatteringTomography3D

/-!
# Solution: 3D Nonlinear Inverse Scattering, Backscattering, Symmetric `m`-Tensor Tomography, and Single-Far-Field Shape Stability
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory FourierTransform Metric Set Filter Laplacian
open scoped RealInnerProductSpace

namespace InverseScatteringTomography3DChallenge

noncomputable section

abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev C3 := EuclideanSpace ℂ (Fin 3)
abbrev e3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ

def vec3 (a b c : ℂ) : C3 := WithLp.toLp 2 ![a, b, c]
def ofReal3 (x : R3) : C3 := WithLp.toLp 2 (fun i => (x i : ℂ))
def cross3 (u v : C3) : C3 :=
  vec3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)
noncomputable def partDeriv3 (j : Fin 3) (f : R3 → ℂ) (x : R3) : ℂ := fderiv ℝ f x (e3 j)
noncomputable def curl3 (E : R3 → C3) (x : R3) : C3 :=
  vec3 (partDeriv3 1 (fun y => E y 2) x - partDeriv3 2 (fun y => E y 1) x)
       (partDeriv3 2 (fun y => E y 0) x - partDeriv3 0 (fun y => E y 2) x)
       (partDeriv3 0 (fun y => E y 1) x - partDeriv3 1 (fun y => E y 0) x)
noncomputable def boxCoordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) : (Fin d → ℝ) ≃ᵐ Rd d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
def boxCube (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d => Set.Ioc (-L / 2) (L / 2)
noncomputable def boxPoint {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (j : Fin (m + 1))
    (t : ℝ) (y : Fin m → ℝ) : Rd (m + 1) := boxCoordEquiv b (j.insertNth t y)
def boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) : Set (Rd d) :=
  {x : Rd d | ∀ j : Fin d, ⟪b j, x⟫ ∈ Set.Ioc (-L / 2) (L / 2)}
noncomputable def boxBoundaryFlux3D (L : ℝ) (u v : R3 → ℂ) : ℂ :=
  ∑ j : Fin 3, ∫ y in boxCube 2 L,
    ((u (boxPoint e3 j (L / 2) y) * partDeriv3 j v (boxPoint e3 j (L / 2) y) -
        partDeriv3 j u (boxPoint e3 j (L / 2) y) * v (boxPoint e3 j (L / 2) y)) -
      (u (boxPoint e3 j (-L / 2) y) * partDeriv3 j v (boxPoint e3 j (-L / 2) y) -
        partDeriv3 j u (boxPoint e3 j (-L / 2) y) * v (boxPoint e3 j (-L / 2) y)))
noncomputable def scalarPlaneWave3D (k : ℝ) (θ x : R3) : ℂ := Complex.exp (Complex.I * (k : ℂ) * (⟪x, θ⟫ : ℂ))
noncomputable def emPlaneWaveE (k : ℝ) (θ : R3) (p : C3) (x : R3) : C3 := scalarPlaneWave3D k θ x • p
noncomputable def vecMaxwellBoundaryFlux3D (L : ℝ) (E₀ W : R3 → C3) : ℂ :=
  ∑ j : Fin 3, ∫ y in boxCube 2 L,
    ((cross3 (curl3 W (boxPoint e3 j (L / 2) y)) (E₀ (boxPoint e3 j (L / 2) y)) -
        cross3 (curl3 E₀ (boxPoint e3 j (L / 2) y)) (W (boxPoint e3 j (L / 2) y))) j -
      (cross3 (curl3 W (boxPoint e3 j (-L / 2) y)) (E₀ (boxPoint e3 j (-L / 2) y)) -
        cross3 (curl3 E₀ (boxPoint e3 j (-L / 2) y)) (W (boxPoint e3 j (-L / 2) y))) j)

noncomputable def helmholtzGreen3D (k : ℝ) (z : R3) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (‖z‖ : ℂ)) / ((4 * Real.pi * ‖z‖ : ℝ) : ℂ)
def IsLippmannSchwingerSol (k : ℝ) (θ : R3) (X : Set R3)
    (q : Lp ℂ 2 (volume : Measure R3)) (u : Lp ℂ ⊤ (volume.restrict X)) : Prop :=
  ∀ᵐ x ∂(volume.restrict X),
    (u : R3 → ℂ) x = scalarPlaneWave3D k θ x -
      ∫ y in X, helmholtzGreen3D k (x - y) * ((q : R3 → ℂ) y * (u : R3 → ℂ) y)
noncomputable def backscatterAmp (k : ℝ) (θ : R3) (X : Set R3)
    (q : Lp ℂ 2 (volume : Measure R3)) (u : Lp ℂ ⊤ (volume.restrict X)) : ℂ :=
  -∫ x in X, scalarPlaneWave3D k θ x * ((q : R3 → ℂ) x * (u : R3 → ℂ) x)
noncomputable def backscatterToFourier (B : ℝ → R3 → ℂ) (ξ : R3) : ℂ :=
  if ξ = 0 then 0 else -B (Real.pi * ‖ξ‖) (-(‖ξ‖⁻¹ • ξ))
noncomputable def nonlinearBackscatterContractConst (R K η : ℝ) : ℝ :=
  (4 * Real.pi / 3) * Real.sqrt (R ^ 3 * K ^ 3) * (η * (2 - η) / (1 - η) ^ 2)

abbrev SymTensor (m : ℕ) := R3 → (Fin m → Fin 3) → ℂ
def IsSymTensor {m : ℕ} (T : (Fin m → Fin 3) → ℂ) : Prop := ∀ σ : Equiv.Perm (Fin m), ∀ idx, T (idx ∘ σ) = T idx
def tensorDiag {m : ℕ} (T : (Fin m → Fin 3) → ℂ) (θ : R3) : ℂ :=
  ∑ idx : Fin m → Fin 3, T idx * ∏ k : Fin m, (θ (idx k) : ℂ)
def tensorMap {m : ℕ} (A : Matrix (Fin 3) (Fin 3) ℂ) (T : (Fin m → Fin 3) → ℂ) (idx : Fin m → Fin 3) : ℂ :=
  ∑ j : Fin m → Fin 3, T j * ∏ k : Fin m, A (idx k) (j k)
noncomputable def rayTransformM {m : ℕ} (f : SymTensor m) (x θ : R3) : ℂ :=
  ∫ t : ℝ, tensorDiag (f (x + t • θ)) θ
noncomputable def projPerpMat (ξ : R3) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => (if i = j then 1 else 0) - ((‖ξ‖⁻¹ * ξ i : ℝ) : ℂ) * ((‖ξ‖⁻¹ * ξ j : ℝ) : ℂ)
noncomputable def solProjM (m : ℕ) (ξ : R3) (T : (Fin m → Fin 3) → ℂ) : (Fin m → Fin 3) → ℂ :=
  tensorMap (projPerpMat ξ) T
def crossMat3C (ξ : R3) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -(ξ 2 : ℂ), (ξ 1 : ℂ); (ξ 2 : ℂ), 0, -(ξ 0 : ℂ); -(ξ 1 : ℂ), (ξ 0 : ℂ), 0]
def saintVenantM (m : ℕ) (ξ : R3) (T : (Fin m → Fin 3) → ℂ) : (Fin m → Fin 3) → ℂ :=
  tensorMap (crossMat3C ξ) T
def symProd {m : ℕ} (ξ : R3) (w : (Fin m → Fin 3) → ℂ) (idx : Fin (m + 1) → Fin 3) : ℂ :=
  ((m + 1 : ℂ)⁻¹) * ∑ p : Fin (m + 1), (ξ (idx p) : ℂ) * w (idx ∘ p.succAbove)
noncomputable def probeDir (b : OrthonormalBasis (Fin 3) ℝ R3) {m : ℕ} (r : Fin (m + 1)) : R3 :=
  (1 / Real.sqrt (1 + (r : ℝ) ^ 2)) • (b 0 + (r : ℝ) • b 1)
noncomputable def lagrangeWeight (m : ℕ) (k r : Fin (m + 1)) : ℂ :=
  ((m.choose k.1 : ℂ)⁻¹) * ((Real.sqrt (1 + (r : ℝ) ^ 2) : ℂ) ^ m) *
    (Lagrange.basis (Finset.univ : Finset (Fin (m + 1))) (fun j : Fin (m + 1) => (j : ℂ)) r).coeff k.1
noncomputable def sharafutdinovConst (m : ℕ) : ℝ :=
  ∑ k : Fin (m + 1), (m.choose k.1 : ℝ) * ∑ r : Fin (m + 1), ‖lagrangeWeight m k r‖ ^ 2

def openBox3D (lo hi : Fin 3 → ℝ) : Set R3 := {x | ∀ j : Fin 3, lo j < x j ∧ x j < hi j}
def boxMinSide3D (lo hi : Fin 3 → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j => hi j - lo j)
def boxDist3D (lo₁ hi₁ lo₂ hi₂ : Fin 3 → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => max |lo₁ j - lo₂ j| |hi₁ j - hi₂ j|)
def shiftedCornerCube3D (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3) (δ : ℝ) : Set R3 :=
  {x | ∀ j : Fin 3, 0 < (U.symm (x - x₀)) j ∧ (U.symm (x - x₀)) j < δ}
noncomputable def farFieldAmp3D (k R : ℝ) (η : Lp ℂ 2 (volume : Measure R3))
    (u : Lp ℂ ⊤ (volume.restrict (Metric.closedBall (0 : R3) R))) (ω : R3) : ℂ :=
  ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
    ∫ y in Metric.closedBall (0 : R3) R,
      Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * ((η : R3 → ℂ) y * (u : R3 → ℂ) y)
noncomputable def shapeStabCMin (c₀ C_PW_sum : ℝ) : ℝ := c₀ ^ 2 / (103680 * Real.pi ^ 2 * C_PW_sum)
noncomputable def shapeStabKExp (k R : ℝ) : ℝ := 1 + 2 * Real.sqrt 3 * R + 3 * k * R * (1 + 2 / k) ^ 4
noncomputable def twoCuboidKTau (k R h_min c₀ L_lip M₁ M₂ : ℝ) : ℝ :=
  max (max |k| 1 * (2 * R) ^ 4)
    (3 * (27 * (L_lip * (2 * R) + (M₁ + c₀) * (1 + 2 * R / h_min)) * (8 * R) ^ 3 +
      3456 * M₂ * (8 * R ^ 3)) / c₀)

section Bridge

private lemma mem_supportedL2_of_ae_zero {X : Set R3} (hX : MeasurableSet X)
    {q : Lp ℂ 2 (volume : Measure R3)} (hsupp : ∀ᵐ x ∂volume, x ∉ X → (q : R3 → ℂ) x = 0) :
    q ∈ MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence.SupportedL2 X hX := by
  rw [MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence.mem_supportedL2_iff]
  apply Lp.ext
  filter_upwards [MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence.spatialProj_coeFn X hX q,
    hsupp] with x hx h0
  by_cases hmem : x ∈ X
  · rw [hx, Set.indicator_of_mem hmem]
  · rw [hx, Set.indicator_of_notMem hmem, h0 hmem]

private lemma lippmannSchwinger_eq_schrodingerTotalField {k : ℝ} {θ : R3} {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (q : MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence.SupportedL2 X hX)
    (hq : Real.sqrt (R / (2 * Real.pi)) * ‖q‖ < 1)
    {u : Lp ℂ ⊤ (volume.restrict X)}
    (hu : IsLippmannSchwingerSol k θ X (q : Lp ℂ 2 (volume : Measure R3)) u) :
    u = MathlibExt.Analysis.Scattering.BackscatteringUniqueness.schrodingerTotalField k θ hX hR hXsub q := by
  refine MathlibExt.Analysis.Scattering.BackscatteringUniqueness.schrodingerTotalField_unique
    k θ hX hR hXsub q hq ?_
  apply Lp.ext
  filter_upwards [hu,
    Lp.coeFn_add (MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.incidentPlaneWave k θ X)
      (MathlibExt.Analysis.Scattering.BackscatteringUniqueness.schrodingerVolumeOp k hX hR hXsub q u),
    MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.incidentPlaneWave_coeFn k θ X,
    MathlibExt.Analysis.Scattering.BackscatteringUniqueness.schrodingerVolumeOp_coeFn k hX hR hXsub q u]
    with x h1 h2 h3 h4
  rw [h2, Pi.add_apply, h3, h4]
  unfold MathlibExt.Analysis.Scattering.BackscatteringUniqueness.schrodingerVolumeRaw
  rw [← sub_eq_add_neg]
  exact h1

private lemma schrodingerTotalField_isLippmannSchwinger {k : ℝ} {θ : R3} {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (q : MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence.SupportedL2 X hX)
    (hq : Real.sqrt (R / (2 * Real.pi)) * ‖q‖ < 1) :
    IsLippmannSchwingerSol k θ X (q : Lp ℂ 2 (volume : Measure R3))
      (MathlibExt.Analysis.Scattering.BackscatteringUniqueness.schrodingerTotalField k θ hX hR hXsub q) := by
  set u := MathlibExt.Analysis.Scattering.BackscatteringUniqueness.schrodingerTotalField k θ hX hR hXsub q
  have hls := MathlibExt.Analysis.Scattering.BackscatteringUniqueness.schrodingerTotalField_eq_ls
    k θ hX hR hXsub q hq
  have hae_eq : (u : R3 → ℂ) =ᵐ[volume.restrict X]
      ((MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.incidentPlaneWave k θ X +
        MathlibExt.Analysis.Scattering.BackscatteringUniqueness.schrodingerVolumeOp k hX hR hXsub q u :
        Lp ℂ ⊤ (volume.restrict X)) : R3 → ℂ) := by
    rw [← hls]
  filter_upwards [hae_eq,
    Lp.coeFn_add (MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.incidentPlaneWave k θ X)
      (MathlibExt.Analysis.Scattering.BackscatteringUniqueness.schrodingerVolumeOp k hX hR hXsub q u),
    MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.incidentPlaneWave_coeFn k θ X,
    MathlibExt.Analysis.Scattering.BackscatteringUniqueness.schrodingerVolumeOp_coeFn k hX hR hXsub q u]
    with x h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4]
  unfold MathlibExt.Analysis.Scattering.BackscatteringUniqueness.schrodingerVolumeRaw
  rw [← sub_eq_add_neg]; rfl

private lemma scalarPlaneWave3D_eq_planeWaveFun (k : ℝ) (θ x : R3) :
    scalarPlaneWave3D k θ x =
      MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.planeWaveFun k θ x := rfl

private lemma backscatterAmp_eq_nonlinearBackscatter3D (k : ℝ) (θ : R3)
    {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (q : MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence.SupportedL2 X hX)
    {u : Lp ℂ ⊤ (volume.restrict X)}
    (hu : u = MathlibExt.Analysis.Scattering.BackscatteringUniqueness.schrodingerTotalField k θ hX hR hXsub q) :
    backscatterAmp k θ X (q : Lp ℂ 2 (volume : Measure R3)) u =
      MathlibExt.Analysis.Scattering.BackscatteringUniqueness.nonlinearBackscatter3D k θ hX hR hXsub q := by
  subst hu
  unfold backscatterAmp MathlibExt.Analysis.Scattering.BackscatteringUniqueness.nonlinearBackscatter3D
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  rw [scalarPlaneWave3D_eq_planeWaveFun]

private lemma backscatterToFourier_eq_of_eq (B₁ B₂ : ℝ → R3 → ℂ)
    (hB : ∀ k θ, B₁ k θ = B₂ k θ) (ξ : R3) :
    backscatterToFourier B₁ ξ =
      MathlibExt.Analysis.Scattering.BackscatteringUniqueness.backscatterToFourier 3 B₂ ξ := by
  unfold backscatterToFourier
    MathlibExt.Analysis.Scattering.BackscatteringUniqueness.backscatterToFourier
  by_cases hξ : ξ = 0
  · simp only [if_pos hξ]
  · simp only [if_neg hξ, hB]

private lemma nonlinearBackscatterContractConst_eq (R K η : ℝ) :
    nonlinearBackscatterContractConst R K η =
      MathlibExt.Analysis.Scattering.BackscatteringUniqueness.nonlinearBackscatterContractConst R K η := rfl

end Bridge

theorem cubic_helmholtz_fixed_k_global_uniqueness_3D {L k : ℝ} (hL : 0 < L) (hk : 0 < k)
    {κ₁ κ₂ : R3 → ℂ} (hκ₁_supp : ∀ x, x ∉ boxSetND e3 L → κ₁ x = 0)
    (hκ₂_supp : ∀ x, x ∉ boxSetND e3 L → κ₂ x = 0)
    (hκ₁_int : Integrable κ₁ volume) (hκ₂_int : Integrable κ₂ volume)
    (hκ₁_L2 : MemLp κ₁ 2 volume) (hκ₂_L2 : MemLp κ₂ 2 volume)
    (hdata : ∀ θ₀ θ₁ θ₂ θ₃ : R3, ‖θ₀‖ = 1 → ‖θ₁‖ = 1 → ‖θ₂‖ = 1 → ‖θ₃‖ = 1 →
      ∃ w₁ w₂ : R3 → ℂ, ContDiff ℝ 2 w₁ ∧ ContDiff ℝ 2 w₂ ∧
        (∀ x ∈ boxSetND e3 L, laplacian w₁ x + (k : ℂ) ^ 2 * w₁ x =
          6 * κ₁ x * scalarPlaneWave3D k θ₁ x * scalarPlaneWave3D k θ₂ x * scalarPlaneWave3D k θ₃ x) ∧
        (∀ x ∈ boxSetND e3 L, laplacian w₂ x + (k : ℂ) ^ 2 * w₂ x =
          6 * κ₂ x * scalarPlaneWave3D k θ₁ x * scalarPlaneWave3D k θ₂ x * scalarPlaneWave3D k θ₃ x) ∧
        boxBoundaryFlux3D L (scalarPlaneWave3D k θ₀) w₁ = boxBoundaryFlux3D L (scalarPlaneWave3D k θ₀) w₂) :
    (∀ ξ : R3, 𝓕 (fun x => κ₁ x - κ₂ x) ξ = 0) ∧ κ₁ =ᵐ[volume] κ₂ :=
  MathlibExt.Analysis.Scattering.NonlinearKerrMaxwellInverse3D.cubic_helmholtz_fixed_k_global_uniqueness_3D
    hL hk hκ₁_supp hκ₂_supp hκ₁_int hκ₂_int hκ₁_L2 hκ₂_L2 hdata

set_option maxHeartbeats 1600000 in
theorem kerr_maxwell_fixed_k_uniqueness_and_holder_stability_3D {L α S_H : ℝ}
    (hL : 0 < L) (hα : 0 < α) (hSH : 0 ≤ S_H) {χ₁ χ₂ : R3 → ℂ}
    (hχ₁_supp : ∀ x, x ∉ boxSetND e3 L → χ₁ x = 0) (hχ₂_supp : ∀ x, x ∉ boxSetND e3 L → χ₂ x = 0)
    (hχ₁_int : Integrable χ₁ volume) (hχ₂_int : Integrable χ₂ volume)
    (hχ₁_L2 : MemLp χ₁ 2 volume) (hχ₂_L2 : MemLp χ₂ 2 volume)
    (hsob_int : Integrable (fun ξ : R3 => ‖ξ‖ ^ (2 * α) * ‖𝓕 (fun x => χ₁ x - χ₂ x) ξ‖ ^ 2) volume)
    (hsob_le : ∫ ξ : R3, ‖ξ‖ ^ (2 * α) * ‖𝓕 (fun x => χ₁ x - χ₂ x) ξ‖ ^ 2 ≤ S_H ^ 2) :
    let hdiff_L2 : MemLp (fun x => χ₁ x - χ₂ x) 2 volume := hχ₁_L2.sub hχ₂_L2
    (∀ (k : ℝ), 0 < k →
      (∀ θ₀ θ₁ θ₂ θ₃ p : R3, ‖θ₀‖ = 1 → ‖θ₁‖ = 1 → ‖θ₂‖ = 1 → ‖θ₃‖ = 1 → ‖p‖ = 1 →
        ⟪p, θ₀⟫ = 0 → ⟪p, θ₁⟫ = 0 → ⟪p, θ₂⟫ = 0 → ⟪p, θ₃⟫ = 0 →
        ∃ W₁ W₂ : R3 → C3, (∀ i : Fin 3, ContDiff ℝ 3 (fun y => W₁ y i)) ∧
          (∀ i : Fin 3, ContDiff ℝ 3 (fun y => W₂ y i)) ∧
          (∀ x ∈ boxSetND e3 L, curl3 (curl3 W₁) x - (k : ℂ) ^ 2 • W₁ x +
            (6 * χ₁ x * scalarPlaneWave3D k θ₁ x * scalarPlaneWave3D k θ₂ x * scalarPlaneWave3D k θ₃ x) • ofReal3 p = 0) ∧
          (∀ x ∈ boxSetND e3 L, curl3 (curl3 W₂) x - (k : ℂ) ^ 2 • W₂ x +
            (6 * χ₂ x * scalarPlaneWave3D k θ₁ x * scalarPlaneWave3D k θ₂ x * scalarPlaneWave3D k θ₃ x) • ofReal3 p = 0) ∧
          vecMaxwellBoundaryFlux3D L (emPlaneWaveE k θ₀ (ofReal3 p)) W₁ =
            vecMaxwellBoundaryFlux3D L (emPlaneWaveE k θ₀ (ofReal3 p)) W₂) →
      (∀ ξ : R3, 𝓕 (fun x => χ₁ x - χ₂ x) ξ = 0) ∧ χ₁ =ᵐ[volume] χ₂) ∧
    (∀ (δ : ℝ), 0 < δ →
      let k_opt : ℝ := (Real.pi / 2) * δ ^ (-(2 / (2 * α + 3)))
      (∀ θ₀ θ₁ θ₂ θ₃ p : R3, ‖θ₀‖ = 1 → ‖θ₁‖ = 1 → ‖θ₂‖ = 1 → ‖θ₃‖ = 1 → ‖p‖ = 1 →
        ⟪p, θ₀⟫ = 0 → ⟪p, θ₁⟫ = 0 → ⟪p, θ₂⟫ = 0 → ⟪p, θ₃⟫ = 0 →
        ∃ W₁ W₂ : R3 → C3, (∀ i : Fin 3, ContDiff ℝ 3 (fun y => W₁ y i)) ∧
          (∀ i : Fin 3, ContDiff ℝ 3 (fun y => W₂ y i)) ∧
          (∀ x ∈ boxSetND e3 L, curl3 (curl3 W₁) x - (k_opt : ℂ) ^ 2 • W₁ x +
            (6 * χ₁ x * scalarPlaneWave3D k_opt θ₁ x * scalarPlaneWave3D k_opt θ₂ x * scalarPlaneWave3D k_opt θ₃ x) • ofReal3 p = 0) ∧
          (∀ x ∈ boxSetND e3 L, curl3 (curl3 W₂) x - (k_opt : ℂ) ^ 2 • W₂ x +
            (6 * χ₂ x * scalarPlaneWave3D k_opt θ₁ x * scalarPlaneWave3D k_opt θ₂ x * scalarPlaneWave3D k_opt θ₃ x) • ofReal3 p = 0) ∧
          ‖vecMaxwellBoundaryFlux3D L (emPlaneWaveE k_opt θ₀ (ofReal3 p)) W₁ -
            vecMaxwellBoundaryFlux3D L (emPlaneWaveE k_opt θ₀ (ofReal3 p)) W₂‖ ≤ δ) →
      ‖hdiff_L2.toLp (fun x => χ₁ x - χ₂ x)‖ ≤ (Real.sqrt 8 / 6 + S_H) * δ ^ (2 * α / (2 * α + 3))) :=
  MathlibExt.Analysis.Scattering.NonlinearKerrMaxwellInverse3D.kerr_maxwell_fixed_k_uniqueness_and_holder_stability_3D
    hL hα hSH hχ₁_supp hχ₂_supp hχ₁_int hχ₂_int hχ₁_L2 hχ₂_L2 hsob_int hsob_le

theorem nonlinearBackscatter3D_visible_uniqueness {X : Set R3} (hX : MeasurableSet X)
    {R K η θ_vis : ℝ} (hR : 0 < R) (hK : 0 < K) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hη_nn : 0 ≤ η) (hη : η < 1) (hθ_nn : 0 ≤ θ_vis) (hθ_lt : θ_vis < 1)
    (hcontract : nonlinearBackscatterContractConst R K η < Real.sqrt (1 - θ_vis ^ 2))
    {q₁ q₂ : Lp ℂ 2 (volume : Measure R3)}
    (hq₁_supp : ∀ᵐ x ∂volume, x ∉ X → (q₁ : R3 → ℂ) x = 0)
    (hq₂_supp : ∀ᵐ x ∂volume, x ∉ X → (q₂ : R3 → ℂ) x = 0)
    (hq₁ : Real.sqrt (R / (2 * Real.pi)) * ‖q₁‖ ≤ η) (hq₂ : Real.sqrt (R / (2 * Real.pi)) * ‖q₂‖ ≤ η)
    (htail : ∫ ξ in (closedBall (0 : R3) K)ᶜ, ‖𝓕 ((q₁ - q₂ : Lp ℂ 2 (volume : Measure R3)) : R3 → ℂ) ξ‖ ^ 2 ≤
      θ_vis ^ 2 * ‖q₁ - q₂‖ ^ 2)
    (heq : ∀ (k : ℝ) (θ : R3), 0 < k → k ≤ Real.pi * K → ‖θ‖ = 1 →
      ∀ (u₁ u₂ : Lp ℂ ⊤ (volume.restrict X)),
        IsLippmannSchwingerSol k θ X q₁ u₁ → IsLippmannSchwingerSol k θ X q₂ u₂ →
        backscatterAmp k θ X q₁ u₁ = backscatterAmp k θ X q₂ u₂) :
    q₁ = q₂ := by
  let Q₁ : MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence.SupportedL2 X hX :=
    ⟨q₁, mem_supportedL2_of_ae_zero hX hq₁_supp⟩
  let Q₂ : MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence.SupportedL2 X hX :=
    ⟨q₂, mem_supportedL2_of_ae_zero hX hq₂_supp⟩
  have hQeq : Q₁ = Q₂ :=
    MathlibExt.Analysis.Scattering.BackscatteringUniqueness.nonlinearBackscatter3D_visible_uniqueness
      hX hR hK hXsub hη_nn hη hθ_nn hθ_lt hcontract hq₁ hq₂ htail
      (fun k θ hk hkK hθ => heq k θ hk hkK hθ _ _
        (schrodingerTotalField_isLippmannSchwinger hX hR hXsub Q₁ (lt_of_le_of_lt hq₁ hη))
        (schrodingerTotalField_isLippmannSchwinger hX hR hXsub Q₂ (lt_of_le_of_lt hq₂ hη)))
  exact congrArg Subtype.val hQeq

set_option maxHeartbeats 800000 in
theorem nonlinearBackscatter3D_sobolev_stability {X : Set R3} (hX : MeasurableSet X)
    {R K η s S δ : ℝ} (hR : 0 < R) (hK : 0 < K) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hη_nn : 0 ≤ η) (hη : η < 1) (hs : 0 < s) (hS : 0 ≤ S) (hδ_nn : 0 ≤ δ)
    (hcontract : nonlinearBackscatterContractConst R K η < 1)
    {q₁ q₂ : Lp ℂ 2 (volume : Measure R3)}
    (hq₁_supp : ∀ᵐ x ∂volume, x ∉ X → (q₁ : R3 → ℂ) x = 0)
    (hq₂_supp : ∀ᵐ x ∂volume, x ∉ X → (q₂ : R3 → ℂ) x = 0)
    (hq₁ : Real.sqrt (R / (2 * Real.pi)) * ‖q₁‖ ≤ η) (hq₂ : Real.sqrt (R / (2 * Real.pi)) * ‖q₂‖ ≤ η)
    (hsob_int : Integrable (fun ξ : R3 => ‖ξ‖ ^ (2 * s) * ‖𝓕 ((q₁ - q₂ : Lp ℂ 2 (volume : Measure R3)) : R3 → ℂ) ξ‖ ^ 2))
    (hsob : ∫ ξ : R3, ‖ξ‖ ^ (2 * s) * ‖𝓕 ((q₁ - q₂ : Lp ℂ 2 (volume : Measure R3)) : R3 → ℂ) ξ‖ ^ 2 ≤ S ^ 2)
    (u₁ u₂ : ℝ → R3 → Lp ℂ ⊤ (volume.restrict X))
    (hu₁ : ∀ k θ, IsLippmannSchwingerSol k θ X q₁ (u₁ k θ))
    (hu₂ : ∀ k θ, IsLippmannSchwingerSol k θ X q₂ (u₂ k θ))
    (hdata_int : IntegrableOn (fun ξ : R3 =>
      ‖backscatterToFourier (fun k θ => backscatterAmp k θ X q₁ (u₁ k θ)) ξ -
        backscatterToFourier (fun k θ => backscatterAmp k θ X q₂ (u₂ k θ)) ξ‖ ^ 2) (closedBall (0 : R3) K) volume)
    (hdata_bd : ∫ ξ in closedBall (0 : R3) K,
      ‖backscatterToFourier (fun k θ => backscatterAmp k θ X q₁ (u₁ k θ)) ξ -
        backscatterToFourier (fun k θ => backscatterAmp k θ X q₂ (u₂ k θ)) ξ‖ ^ 2 ≤ δ ^ 2) :
    ‖q₁ - q₂‖ ≤ (δ + K ^ (-s) * S) / (1 - nonlinearBackscatterContractConst R K η) := by
  let Q₁ : MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence.SupportedL2 X hX :=
    ⟨q₁, mem_supportedL2_of_ae_zero hX hq₁_supp⟩
  let Q₂ : MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence.SupportedL2 X hX :=
    ⟨q₂, mem_supportedL2_of_ae_zero hX hq₂_supp⟩
  have hB₁ : ∀ k θ, backscatterAmp k θ X q₁ (u₁ k θ) =
      MathlibExt.Analysis.Scattering.BackscatteringUniqueness.nonlinearBackscatter3D k θ hX hR hXsub Q₁ :=
    fun k θ => backscatterAmp_eq_nonlinearBackscatter3D k θ hX hR hXsub Q₁
      (lippmannSchwinger_eq_schrodingerTotalField hX hR hXsub Q₁ (lt_of_le_of_lt hq₁ hη) (hu₁ k θ))
  have hB₂ : ∀ k θ, backscatterAmp k θ X q₂ (u₂ k θ) =
      MathlibExt.Analysis.Scattering.BackscatteringUniqueness.nonlinearBackscatter3D k θ hX hR hXsub Q₂ :=
    fun k θ => backscatterAmp_eq_nonlinearBackscatter3D k θ hX hR hXsub Q₂
      (lippmannSchwinger_eq_schrodingerTotalField hX hR hXsub Q₂ (lt_of_le_of_lt hq₂ hη) (hu₂ k θ))
  have hfun_eq : (fun ξ : R3 =>
      ‖backscatterToFourier (fun k θ => backscatterAmp k θ X q₁ (u₁ k θ)) ξ -
        backscatterToFourier (fun k θ => backscatterAmp k θ X q₂ (u₂ k θ)) ξ‖ ^ 2) =
      (fun ξ : R3 =>
      ‖MathlibExt.Analysis.Scattering.BackscatteringUniqueness.backscatterToFourier 3
          (fun k θ => MathlibExt.Analysis.Scattering.BackscatteringUniqueness.nonlinearBackscatter3D k θ hX hR hXsub Q₁) ξ -
        MathlibExt.Analysis.Scattering.BackscatteringUniqueness.backscatterToFourier 3
          (fun k θ => MathlibExt.Analysis.Scattering.BackscatteringUniqueness.nonlinearBackscatter3D k θ hX hR hXsub Q₂) ξ‖ ^ 2) := by
    funext ξ
    rw [backscatterToFourier_eq_of_eq _ _ hB₁ ξ, backscatterToFourier_eq_of_eq _ _ hB₂ ξ]
  rw [hfun_eq] at hdata_int hdata_bd
  rw [nonlinearBackscatterContractConst_eq] at hcontract ⊢
  have hQsub : ((Q₁ - Q₂ : MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence.SupportedL2 X hX) :
      Lp ℂ 2 (volume : Measure R3)) = q₁ - q₂ := Submodule.coe_sub Q₁ Q₂
  have hQnorm : ‖Q₁ - Q₂‖ = ‖q₁ - q₂‖ := congrArg norm hQsub
  rw [← hQsub] at hsob_int hsob
  rw [← hQnorm]
  exact MathlibExt.Analysis.Scattering.BackscatteringUniqueness.nonlinearBackscatter3D_sobolev_stability
    hX hR hK hXsub hη_nn hη hs hS hδ_nn hcontract hq₁ hq₂ hsob_int hsob hdata_int hdata_bd

theorem rayTransformM_solenoidal_injective_and_potential_kernel_3D {m : ℕ} {f : SymTensor m}
    (hf1 : ∀ idx : Fin m → Fin 3, Integrable (fun x => f x idx) volume)
    (hfsym : ∀ x : R3, IsSymTensor (f x))
    (hdata : ∀ (x θ : R3), ‖θ‖ = 1 → rayTransformM f x θ = 0) :
    (∀ ξ : R3, ξ ≠ 0 → solProjM m ξ (fun idx => 𝓕 (fun x => f x idx) ξ) = 0) ∧
    (∀ ξ : R3, ξ ≠ 0 → saintVenantM m ξ (fun idx => 𝓕 (fun x => f x idx) ξ) = 0) ∧
    ((∀ idx : Fin m → Fin 3, MemLp (fun x => f x idx) 2 volume) →
      (∀ ξ : R3, ξ ≠ 0 → solProjM m ξ (fun idx => 𝓕 (fun x => f x idx) ξ) = fun idx => 𝓕 (fun x => f x idx) ξ) →
      ∀ idx : Fin m → Fin 3, (fun x => f x idx) =ᵐ[volume] 0) ∧
    (∀ (g : SymTensor (m + 1)),
      (∀ idx, Integrable (fun x => g x idx) volume) → (∀ x, IsSymTensor (g x)) →
      (∀ x θ, ‖θ‖ = 1 → rayTransformM g x θ = 0) →
      ∀ ξ : R3, ξ ≠ 0 → ∃ w : (Fin m → Fin 3) → ℂ, IsSymTensor w ∧
        (fun idx => 𝓕 (fun x => g x idx) ξ) = symProd ξ w) := by
  have h1 := MathlibExt.Analysis.IntegralGeometry.TensorTomography3D.rayTransformM_solenoidal_injective_and_kernel_3D
    hf1 hfsym hdata
  exact ⟨h1.1, h1.2.1, h1.2.2, fun g hg1 hgsym hgdata ξ hξ =>
    MathlibExt.Analysis.IntegralGeometry.TensorTomography3D.rayTransformM_potential_kernel_characterization_3D
      hg1 hgsym hgdata hξ⟩

theorem rayTransformM_solenoidal_L2_stability_3D {m : ℕ} {f : SymTensor m}
    (hf1 : ∀ idx : Fin m → Fin 3, Integrable (fun x => f x idx) volume)
    (hf2 : ∀ idx : Fin m → Fin 3, MemLp (fun x => f x idx) 2 volume)
    (hfsym : ∀ x : R3, IsSymTensor (f x)) (b : R3 → OrthonormalBasis (Fin 3) ℝ R3)
    (hb2 : ∀ ξ : R3, ξ ≠ 0 → b ξ 2 = (‖ξ‖⁻¹ : ℝ) • ξ) (S : Fin (m + 1) → R3 → ℂ)
    (hS_int : Integrable (fun ξ : R3 => ∑ r : Fin (m + 1), ‖S r ξ‖ ^ 2) volume)
    (hS_match : ∀ᵐ ξ : R3 ∂volume, ∀ r : Fin (m + 1),
      S r ξ = tensorDiag (fun idx => 𝓕 (fun x => f x idx) ξ) (probeDir (b ξ) r))
    (hsol_int : ∀ idx : Fin m → Fin 3,
      Integrable (fun ξ : R3 => ‖solProjM m ξ (fun j => 𝓕 (fun x => f x j) ξ) idx‖ ^ 2) volume) :
    ∑ idx : Fin m → Fin 3, ∫ ξ : R3, ‖solProjM m ξ (fun j => 𝓕 (fun x => f x j) ξ) idx‖ ^ 2 ≤
      sharafutdinovConst m * ∫ ξ : R3, ∑ r : Fin (m + 1), ‖S r ξ‖ ^ 2 :=
  MathlibExt.Analysis.IntegralGeometry.TensorTomography3D.rayTransformM_solenoidal_L2_stability_3D
    hf1 hf2 hfsym b hb2 S hS_int hS_match hsol_int

set_option maxHeartbeats 800000 in
theorem explicit_single_farField_cuboid_stability_3D
    {lo₁ hi₁ lo₂ hi₂ : Fin 3 → ℝ} (hlt₁ : ∀ j, lo₁ j < hi₁ j) (hlt₂ : ∀ j, lo₂ j < hi₂ j)
    {k R h_min c₀ L_lip M₁ M₂ ε_ff : ℝ} {q₀ : ℂ}
    (hk : 0 < k) (hR : 0 < R) (hh : 0 < h_min) (hc₀ : 0 < c₀) (hq₀ : c₀ ≤ ‖q₀‖)
    (hLl : 0 ≤ L_lip) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hD1R : openBox3D lo₁ hi₁ ⊆ closedBall (0 : R3) R) (hD2R : openBox3D lo₂ hi₂ ⊆ closedBall (0 : R3) R)
    (hside1 : h_min ≤ boxMinSide3D lo₁ hi₁) (hside2 : h_min ≤ boxMinSide3D lo₂ hi₂)
    (η₁ η₂ : Lp ℂ 2 (volume : Measure R3)) (u₁ u₂ : Lp ℂ ⊤ (volume.restrict (closedBall (0 : R3) R)))
    (hCpos : 0 < (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) * (‖η₁‖ * ‖u₁‖ + ‖η₂‖ * ‖u₂‖))
    (hsupp1 : ∀ x ∉ openBox3D lo₁ hi₁, (η₁ : R3 → ℂ) x = 0)
    (hsupp2 : ∀ x ∉ openBox3D lo₂ hi₂, (η₂ : R3 → ℂ) x = 0)
    (hbd1 : ∀ x ∈ openBox3D lo₁ hi₁, ‖(k : ℂ) ^ 2 * (η₁ : R3 → ℂ) x * (u₁ : R3 → ℂ) x‖ ≤ M₁)
    (hbd2 : ∀ x ∈ openBox3D lo₂ hi₂, ‖(k : ℂ) ^ 2 * (η₂ : R3 → ℂ) x * (u₂ : R3 → ℂ) x‖ ≤ M₂)
    (hlip1 : ∀ (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
      shiftedCornerCube3D x₀ U (min (boxDist3D lo₁ hi₁ lo₂ hi₂) (boxMinSide3D lo₁ hi₁)) ⊆ openBox3D lo₁ hi₁ →
      ∀ x ∈ shiftedCornerCube3D x₀ U (min (boxDist3D lo₁ hi₁ lo₂ hi₂) (boxMinSide3D lo₁ hi₁)),
        ‖(k : ℂ) ^ 2 * (η₁ : R3 → ℂ) x * (u₁ : R3 → ℂ) x - q₀‖ ≤ L_lip * ‖x - x₀‖)
    (hlip2 : ∀ (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
      shiftedCornerCube3D x₀ U (min (boxDist3D lo₁ hi₁ lo₂ hi₂) (boxMinSide3D lo₂ hi₂)) ⊆ openBox3D lo₂ hi₂ →
      ∀ x ∈ shiftedCornerCube3D x₀ U (min (boxDist3D lo₁ hi₁ lo₂ hi₂) (boxMinSide3D lo₂ hi₂)),
        ‖(k : ℂ) ^ 2 * (η₂ : R3 → ℂ) x * (u₂ : R3 → ℂ) x - q₀‖ ≤ L_lip * ‖x - x₀‖)
    (hff : ∀ ω : R3, ‖ω‖ = 1 → ‖farFieldAmp3D k R η₁ u₁ ω - farFieldAmp3D k R η₂ u₂ ω‖ ≤ ε_ff)
    (hε0 : 0 < ε_ff)
    (hεlt : ε_ff < shapeStabCMin c₀ ((k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) * (‖η₁‖ * ‖u₁‖ + ‖η₂‖ * ‖u₂‖))) :
    boxDist3D lo₁ hi₁ lo₂ hi₂ ≤
      (shapeStabKExp k R * twoCuboidKTau k R h_min c₀ L_lip (max M₁ M₂) (max M₁ M₂) ^ 4) ^ (1 / 16 : ℝ) /
        (Real.log (shapeStabCMin c₀ ((k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
          (‖η₁‖ * ‖u₁‖ + ‖η₂‖ * ‖u₂‖)) / ε_ff)) ^ (1 / 16 : ℝ) := by
  let D₁ : MathlibExt.Analysis.Scattering.ExplicitSingleFarFieldShapeStability3D.Cuboid3D := ⟨lo₁, hi₁, hlt₁⟩
  let D₂ : MathlibExt.Analysis.Scattering.ExplicitSingleFarFieldShapeStability3D.Cuboid3D := ⟨lo₂, hi₂, hlt₂⟩
  have hη₁_mem : η₁ ∈ MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence.SupportedL2
      (closedBall (0 : R3) R) measurableSet_closedBall :=
    mem_supportedL2_of_ae_zero measurableSet_closedBall
      (Eventually.of_forall fun x hx => hsupp1 x fun hD => hx (hD1R hD))
  have hη₂_mem : η₂ ∈ MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence.SupportedL2
      (closedBall (0 : R3) R) measurableSet_closedBall :=
    mem_supportedL2_of_ae_zero measurableSet_closedBall
      (Eventually.of_forall fun x hx => hsupp2 x fun hD => hx (hD2R hD))
  exact MathlibExt.Analysis.Scattering.ExplicitSingleFarFieldShapeStability3D.explicit_single_farField_cuboid_stability_3D
    (D₁ := D₁) (D₂ := D₂)
    hk hR hh hc₀ hq₀ hLl hM₁ hM₂ hD1R hD2R hside1 hside2 ⟨η₁, hη₁_mem⟩ ⟨η₂, hη₂_mem⟩ u₁ u₂
    hCpos hsupp1 hsupp2 hbd1 hbd2 hlip1 hlip2 hff hε0 hεlt

end
end InverseScatteringTomography3DChallenge
