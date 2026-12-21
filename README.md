# 3D Nonlinear Inverse Scattering, Backscattering, Symmetric `m`-Tensor Tomography, and Single-Far-Field Shape Stability in Lean 4

Consolidated, Mathlib-only Lean 4 (`v4.36.0`) formalization uniting four 3D inverse-scattering
and integral-geometry pillars with zero `sorry` and strictly standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **3D Cubic Nonlinear Helmholtz & Vector Kerr–Maxwell Inverse Problems**
   (`cubic_helmholtz_fixed_k_global_uniqueness_3D`, `kerr_maxwell_fixed_k_uniqueness_and_holder_stability_3D`):
   higher-order linearization fixed-frequency global uniqueness and optimal-frequency polynomial
   Hölder $L^2$ stability $\le (\sqrt{8}/6 + S_H)\,\delta^{2\alpha/(2\alpha+3)}$, beating
   Mandache's logarithmic barrier.
2. **3D Nonlinear Lippmann–Schwinger Backscattering**
   (`nonlinearBackscatter3D_visible_uniqueness`, `nonlinearBackscatter3D_sobolev_stability`):
   small-potential global uniqueness and unconditional quantitative Sobolev $L^2$ stability from
   monostatic backscattering data $B_q^{\mathrm{nl}}(k, \theta)$.
3. **Sharafutdinov 3D Symmetric `m`-Tensor X-Ray Tomography (`∀ m : ℕ`)**
   (`rayTransformM_solenoidal_injective_and_potential_kernel_3D`, `rayTransformM_solenoidal_L2_stability_3D`):
   explicit Lagrange–Fourier reconstruction, Helmholtz–Hodge solenoidal injectivity, Saint-Venant
   annihilation, potential-field kernel characterization, and global solenoidal $L^2$ stability.
4. **Explicit Single-Far-Field 3D Cuboid Shape Stability**
   (`explicit_single_farField_cuboid_stability_3D`):
   explicit closed-form $1/16$th-root logarithmic stability from a single incident wave,
   quantifying Blåsten's (2018) corner-vanishing uniqueness.

## Verification

```bash
lake exe cache get
python3 check.py
lake build Palomar.Challenge
```

## References

1. M. Lassas, T. Liimatainen, Y.-H. Lin, and M. Salo, *Inverse problems for elliptic equations with
   power type nonlinearities*, J. Math. Pures Appl. **145** (2021), 44–82,
   [doi:10.1016/j.matpur.2020.11.006](https://doi.org/10.1016/j.matpur.2020.11.006).
2. G. Eskin and J. Ralston, *Inverse backscattering*, J. Anal. Math. **58** (1992), 177–190,
   [doi:10.1007/BF02790361](https://doi.org/10.1007/BF02790361).
3. V. A. Sharafutdinov, *Integral Geometry of Tensor Fields*, VSP, Utrecht, 1994, ISBN 978-9067641654.
4. E. Blåsten, *Nonradiating sources and transmission eigenfunctions vanish at corners and edges*,
   SIAM J. Math. Anal. **50** (2018), no. 6, 6255–6270,
   [doi:10.1137/18M1182048](https://doi.org/10.1137/18M1182048).

## License

Apache License 2.0 (see `LICENSE`, `LICENSE.atlas`, and `NOTICE`). Author: Skyler Niedzielski.
