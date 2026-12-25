# Partial-Data 3D Calderón for Unbounded `L^{3/2}` Potentials & Centre-Inside Spherical Isakov (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization of partial-data 3D Calderón uniqueness on flat and spherical hidden boundaries:

1. **`flat_face_partial_data_calderon_L32_3D`** — Flat-face partial-data uniqueness for unbounded `q₁, q₂ ∈ L^{3/2}(ℝ³)` vanishing a.e. outside `closedBall 0 R ∩ halfSpace L` from exterior half-space values `halfCauchyData L R` of locally `L⁶` very-weak solutions tested against odd `C_c^∞` functions across `{⟪x, e₀⟫ = -L/2}`.
2. **`spherical_cap_partial_data_calderon_L32_3D`** — Spherical-cap partial-data uniqueness for unbounded `q₁, q₂ ∈ L^{3/2}(Ω)` on any measurable set `Ω ⊆ ball c ρ` (no openness assumption, no requirement that `closure Ω` meet `sphere c ρ`, allowing `c ∈ Ω`) with `¬ sphere c ρ ⊆ closure Ω`, from equality of the `L⁶(Ω)` very-weak functional sets `domCauchyData c ρ Ω`.
3. **`spherical_cap_L32_unbounded_witness_3D`** — Explicit singular witness `qSing(x) = ‖x‖^{-1/2} ∈ L^{3/2}(Ω) \ L^∞(Ω)` on the half-cut unit ball `capDomain` containing `0`, whose `domCauchyData` differs from that of `0`.
4. **`spherical_isakov_centre_inside_calderon_3D_H1`** — Full Isakov (2007) one-sphere partial-data uniqueness (`q₁ =ᵐ q₂` on `Ω`) for bounded measurable potentials with well-posed Schrödinger forms `IsSchrodWellPosedDom Ω qᵢ` on any bounded measurable set `Ω ⊆ ball c ρ` with `p ∈ sphere c ρ \ closure Ω` (allowing `c ∈ closure Ω`, with no openness assumption on `Ω` and no requirement that `closure Ω` meet `sphere c ρ`). Stated directly in `L²(Ω; ℝ⁴)` jet spaces rather than via a boundary trace operator, with both data arguments `G, H ∈ H10DomOffSet Ω (sphere c ρ)` and interior test space `H10DomSet Ω` (which reduces to `{0}` when `Ω` has empty interior).

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
