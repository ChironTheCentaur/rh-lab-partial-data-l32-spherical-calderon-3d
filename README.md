# Partial-Data 3D Calderón for Unbounded `L^{3/2}` Potentials & Centre-Inside Spherical Isakov (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization of partial-data 3D Calderón uniqueness on flat and spherical hidden boundaries:

1. **`flat_face_partial_data_calderon_L32_3D`** — Flat-face partial-data uniqueness for unbounded `q₁, q₂ ∈ L^{3/2}(ℝ³)` supported in `closedBall 0 R ∩ {⟪x, e₀⟫ > -L/2}` from half-space very-weak `L⁶` Cauchy data (plane `{⟪x, e₀⟫ = -L/2}` unmeasured).
2. **`spherical_cap_partial_data_calderon_L32_3D`** — Spherical-cap partial-data uniqueness for unbounded `q₁, q₂ ∈ L^{3/2}(Ω)` on measurable `Ω ⊆ ball c ρ` with `¬ sphere c ρ ⊆ closure Ω` (allowing `c ∈ Ω`) from partial very-weak `L⁶` Cauchy data on `∂Ω \ sphere c ρ`.
3. **`spherical_cap_L32_unbounded_witness_3D`** — Explicit singular witness `qSing(x) = ‖x‖^{-1/2} ∈ L^{3/2}(Ω) \ L^∞(Ω)` on the half-cut unit ball `capDomain` containing `0`, whose partial Cauchy data differ from those of `0`.
4. **`spherical_isakov_centre_inside_calderon_3D_H1`** — Full Isakov (2007) one-sphere partial-data weak `H¹(Ω)` Dirichlet-to-Neumann uniqueness for bounded measurable potentials on bounded measurable `Ω ⊆ ball c ρ` with `p ∈ sphere c ρ \ closure Ω`, allowing the sphere centre `c` to lie inside `Ω`.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
