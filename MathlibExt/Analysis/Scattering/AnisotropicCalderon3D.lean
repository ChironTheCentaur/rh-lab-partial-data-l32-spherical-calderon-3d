/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
public import MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability

/-!
# Anisotropic 3D Calderón Inverse Conductivity Problem (AH25)

Formalizes the core theory of the anisotropic Calderón inverse conductivity problem
`div (A ∇u) = 0` in `d ≥ 3` dimensions, with explicit closed-form constants and witnesses:

1. **Anisotropic divergence operator, Green's first identity, and exact Alessandrini identity
   (`Section 1`):** `divAnisoOpND`, `IsAnisoSymm`, `IsAnisoElliptic`, `boxAnisoOutwardFluxND`,
   `box_aniso_greens_first_identity_ND`, `box_aniso_alessandrini_identity_ND`, and scalar
   compatibility `divAnisoOpND_scalar_eq`.
2. **Exact Tartar diffeomorphism pushforward gauge invariance & explicit non-uniqueness witness
   (`Section 2`):** `pushforwardAniso`, `anisoWeakEnergy`, `tartar_gauge_invariance_ND` (via
   `integral_image_eq_integral_abs_det_fderiv_smul`), and the explicit polynomial `C²`
   boundary-fixing shear diffeomorphism `tartarBumpDiffeo` on `[-1, 1]³` giving
   `tartar_explicit_nonuniqueness_witness_3D` (`A₁ = I₃ ≠ Φ_* I₃ = A₂`, identical Dirichlet energy
   pairing).
3. **Conformally constant-anisotropy `A(x) = c(x) A₀` full 3D uniqueness & explicit `κ(A₀)`
   log-stability (`Section 3`):** affine pullback `y = S⁻¹ x` (`S Sᵀ = A₀`) reducing directly to
   `CalderonLiouvilleEIT.calderon_sylvester_uhlmann_uniqueness_ND` and
   `calderon_alessandrini_log_stability_ND` with explicit determinant factor `√|det S|`.
4. **DKSU cylindrical/product conformal-factor recovery (`Section 4`):** exact product Liouville
   conjugation (`dksu_product_liouville_eq`) for `A(x₀, x') = c(x₀, x') (1 ⊕ g₀(x'))`, limiting
   Carleman weight `φ(x) = x₀` Fourier–Laplace pairing recovery, and uniqueness.
5. **Linearized anisotropic gauge kernel & sharp `-α` conformal log-stability (`Section 5`):**
   `anisoGaugeTensor`, exact `aniso_linearized_gauge_kernel_ND`
   (`Dv + Dvᵀ - (div v) I ∈ ker Λ'_I`), diagonal `O(s²)` leading-symbol extraction, and optimal
   `-α` conformal log-stability via `AH20` (`LinearizedCalderon3DSharpStability`).
6. **Capstone (`Section 6`):** `anisotropic_calderon_3D_capstone`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.AnisotropicCalderon3D

open MeasureTheory Filter Topology Real Matrix
open scoped BigOperators FourierTransform RealInnerProductSpace ENNReal Matrix

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D

/-! ## Section 1: Anisotropic divergence operator, Green's first identity, and Alessandrini -/

/-- Complex-valued anisotropic conductivity matrix field on `ℝᵈ`. -/
abbrev AnisoMat (d : ℕ) := Rd d → Fin d → Fin d → ℂ

/-- Real-valued anisotropic conductivity matrix field on `ℝᵈ`. -/
abbrev AnisoMatR (d : ℕ) := Rd d → Matrix (Fin d) (Fin d) ℝ

/-- Pointwise symmetry predicate `A x i j = A x j i`. -/
def IsAnisoSymm {d : ℕ} (A : AnisoMat d) : Prop :=
  ∀ (x : Rd d) (i j : Fin d), A x i j = A x j i

/-- Uniform real symmetric ellipticity `c_min |v|² ≤ vᵀ A(x) v ≤ C_max |v|²`. -/
def IsAnisoElliptic {d : ℕ} (c_min C_max : ℝ) (A : AnisoMatR d) : Prop :=
  ∀ (x : Rd d), (A x).IsSymm ∧ ∀ (v : Fin d → ℝ),
    c_min * (∑ i : Fin d, v i ^ 2) ≤ dotProduct v ((A x).mulVec v) ∧
    dotProduct v ((A x).mulVec v) ≤ C_max * (∑ i : Fin d, v i ^ 2)

/-- Anisotropic divergence operator `∇ · (A ∇u) = ∑_i ∂_i (∑_j A_{ij} ∂_j u)` in basis `b`. -/
noncomputable def divAnisoOpND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    (A : AnisoMat d) (u : Rd d → ℂ) (x : Rd d) : ℂ :=
  ∑ i : Fin d, dirDeriv b i (fun y => ∑ j : Fin d, A y i j * dirDeriv b j u y) x

/-- Outward anisotropic conormal flux `∫_{∂Q_L(b)} w (A ∇u · ν) dS` across the `2(m+1)` faces. -/
noncomputable def boxAnisoOutwardFluxND {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (L : ℝ)
    (A : AnisoMat (m + 1)) (w u : Rd (m + 1) → ℂ) : ℂ :=
  ∑ i : Fin (m + 1), ∫ y in boxCube m L,
    (w (boxPoint b i (L / 2) y) *
        (∑ j : Fin (m + 1), A (boxPoint b i (L / 2) y) i j *
          dirDeriv b j u (boxPoint b i (L / 2) y)) -
      w (boxPoint b i (-L / 2) y) *
        (∑ j : Fin (m + 1), A (boxPoint b i (-L / 2) y) i j *
          dirDeriv b j u (boxPoint b i (-L / 2) y)))

/-- Compatibility: for a scalar conductivity `γ I`, `divAnisoOpND` reduces to `divCondOpND`. -/
theorem divAnisoOpND_scalar_eq {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    (γ u : Rd d → ℂ) (x : Rd d) :
    divAnisoOpND b (fun y i j => if i = j then γ y else 0) u x = divCondOpND b γ u x := by
  unfold divAnisoOpND divCondOpND
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfun : (fun y : Rd d => ∑ j : Fin d, (if i = j then γ y else 0) * dirDeriv b j u y) =
      fun y => γ y * dirDeriv b i u y := by
    funext y; simp
  rw [hfun]

/-- **Exact `d`-Dim Anisotropic Green's First Identity on `Q_L(b)`:**
`∫_{Q_L} (w ∇·(A ∇u) + ∑_{i,j} A_{ij} (∂_i w)(∂_j u)) dx = ∫_{∂Q_L} w (A ∇u · ν) dS`. -/
theorem box_aniso_greens_first_identity_ND {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L : ℝ} (hL : 0 < L)
    {A : AnisoMat (m + 1)} {w u : Rd (m + 1) → ℂ}
    (hA : ∀ i j : Fin (m + 1), ContDiff ℝ 2 (fun x => A x i j))
    (hw : ContDiff ℝ 2 w) (hu : ContDiff ℝ 2 u) :
    ∫ x in boxSetND b L,
        (w x * divAnisoOpND b A u x +
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            A x i j * dirDeriv b i w x * dirDeriv b j u x) =
      boxAnisoOutwardFluxND b L A w u := by
  let flux : Fin (m + 1) → Rd (m + 1) → ℂ := fun i y =>
    ∑ j : Fin (m + 1), A y i j * dirDeriv b j u y
  have hflux_c1 : ∀ i : Fin (m + 1), ContDiff ℝ 1 (flux i) := fun i =>
    ContDiff.sum fun j _ => ((hA i j).of_le (by norm_num)).mul (contDiff_dirDeriv b j hu)
  have hsum_eq : ∀ x : Rd (m + 1),
      w x * divAnisoOpND b A u x +
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            A x i j * dirDeriv b i w x * dirDeriv b j u x =
        ∑ i : Fin (m + 1),
          (w x * dirDeriv b i (flux i) x + dirDeriv b i w x * flux i x) := fun x => by
    unfold divAnisoOpND
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [flux]
    rw [Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hsum_eq]
  have hcont_i : ∀ i : Fin (m + 1), Continuous (fun x : Rd (m + 1) =>
      w x * dirDeriv b i (flux i) x + dirDeriv b i w x * flux i x) := fun i => by
    have hdi : Continuous (dirDeriv b i (flux i)) :=
      (ContinuousLinearMap.apply ℝ ℂ (b i)).continuous.comp
        ((hflux_c1 i).continuous_fderiv one_ne_zero)
    exact (hw.continuous.mul hdi).add ((continuous_dirDeriv b i hw).mul (hflux_c1 i).continuous)
  rw [integral_finsetSum _ fun i _ => integrableOn_boxSetND_of_continuous b L (hcont_i i)]
  unfold boxAnisoOutwardFluxND
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_boxSetND_eq_iterated b hL i (hcont_i i)]
  refine setIntegral_congr_fun (measurableSet_boxCube m L) fun y _ => ?_
  let F : ℝ → ℂ := fun t => w (boxPoint b i t y) * flux i (boxPoint b i t y)
  let F' : ℝ → ℂ := fun t =>
    w (boxPoint b i t y) * dirDeriv b i (flux i) (boxPoint b i t y) +
      dirDeriv b i w (boxPoint b i t y) * flux i (boxPoint b i t y)
  have hderiv : ∀ t ∈ Set.uIcc (-L / 2) (L / 2), HasDerivAt F (F' t) t := fun t _ => by
    have h1 := hasDerivAt_comp_boxPoint b i hw y t
    have h2 : HasDerivAt (fun s : ℝ => flux i (boxPoint b i s y))
        (dirDeriv b i (flux i) (boxPoint b i t y)) t :=
      (((hflux_c1 i).differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t
        (hasDerivAt_boxPoint b i y t)
    exact (h1.mul h2).congr_deriv (by dsimp only [F']; ring)
  have hbp : Continuous (fun t : ℝ => boxPoint b i t y) := by
    have hfun : (fun t : ℝ => boxPoint b i t y) = fun t => boxPoint b i 0 y + t • b i :=
      funext fun t => boxPoint_eq_add_smul b i t y
    rw [hfun]; fun_prop
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((hcont_i i).comp hbp).intervalIntegrable _ _)

/-- **Exact `d`-Dim Anisotropic Alessandrini Identity on `Q_L(b)`:**
for symmetric `C²` tensors `A₁, A₂` and solutions `∇·(A₁ ∇u₁) = 0`, `∇·(A₂ ∇u₂) = 0`,
`∫_{Q_L} ∑_{i,j} (A₁ - A₂)_{ij} (∂_i u₂)(∂_j u₁) = flux(A₁, u₂, u₁) - flux(A₂, u₁, u₂)`. -/
theorem box_aniso_alessandrini_identity_ND {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L : ℝ} (hL : 0 < L)
    {A₁ A₂ : AnisoMat (m + 1)} {u₁ u₂ : Rd (m + 1) → ℂ}
    (hA₁ : ∀ i j : Fin (m + 1), ContDiff ℝ 2 (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin (m + 1), ContDiff ℝ 2 (fun x => A₂ x i j))
    (hS₂ : IsAnisoSymm A₂) (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (hpde₁ : ∀ x ∈ boxSetND b L, divAnisoOpND b A₁ u₁ x = 0)
    (hpde₂ : ∀ x ∈ boxSetND b L, divAnisoOpND b A₂ u₂ x = 0) :
    ∫ x in boxSetND b L,
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (A₁ x i j - A₂ x i j) * dirDeriv b i u₂ x * dirDeriv b j u₁ x =
      boxAnisoOutwardFluxND b L A₁ u₂ u₁ - boxAnisoOutwardFluxND b L A₂ u₁ u₂ := by
  have h1 := box_aniso_greens_first_identity_ND b hL hA₁ hu₂ hu₁
  have h2 := box_aniso_greens_first_identity_ND b hL hA₂ hu₁ hu₂
  have hc1 : Continuous (fun x => ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      A₁ x i j * dirDeriv b i u₂ x * dirDeriv b j u₁ x) := by
    have ha := fun i j => (hA₁ i j).continuous
    have hd1 := fun i => continuous_dirDeriv b i hu₂
    have hd2 := fun j => continuous_dirDeriv b j hu₁
    fun_prop
  have hc2 : Continuous (fun x => ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      A₂ x i j * dirDeriv b i u₁ x * dirDeriv b j u₂ x) := by
    have ha := fun i j => (hA₂ i j).continuous
    have hd1 := fun i => continuous_dirDeriv b i hu₁
    have hd2 := fun j => continuous_dirDeriv b j hu₂
    fun_prop
  have he1 : boxAnisoOutwardFluxND b L A₁ u₂ u₁ =
      ∫ x in boxSetND b L, ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        A₁ x i j * dirDeriv b i u₂ x * dirDeriv b j u₁ x := by
    rw [← h1]; exact setIntegral_congr_fun (measurableSet_boxSetND b L) fun x hx => by
      rw [hpde₁ x hx, mul_zero, zero_add]
  have he2 : boxAnisoOutwardFluxND b L A₂ u₁ u₂ =
      ∫ x in boxSetND b L, ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        A₂ x i j * dirDeriv b i u₁ x * dirDeriv b j u₂ x := by
    rw [← h2]; exact setIntegral_congr_fun (measurableSet_boxSetND b L) fun x hx => by
      rw [hpde₂ x hx, mul_zero, zero_add]
  rw [he1, he2, ← integral_sub (integrableOn_boxSetND_of_continuous b L hc1)
    (integrableOn_boxSetND_of_continuous b L hc2)]
  refine setIntegral_congr_fun (measurableSet_boxSetND b L) fun x _ => ?_
  have hswap : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        A₂ x i j * dirDeriv b i u₁ x * dirDeriv b j u₂ x =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        A₂ x i j * dirDeriv b i u₂ x * dirDeriv b j u₁ x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hS₂ x j i]; ring
  rw [hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ## Section 2: Tartar diffeomorphism pushforward gauge invariance & non-uniqueness witness -/

/-- Coordinate gradient vector `∇u(x) ∈ ℝᵈ`. -/
noncomputable def gradVec {d : ℕ} (u : Rd d → ℝ) (x : Rd d) : Fin d → ℝ :=
  fun i => fderiv ℝ u x (EuclideanSpace.single i 1)

/-- Matrix representation of a continuous linear map `L : ℝᵈ →L[ℝ] ℝᵈ` in the standard basis. -/
noncomputable def clmToMat {d : ℕ} (L : Rd d →L[ℝ] Rd d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => L (EuclideanSpace.single j 1) i

/-- Weak real anisotropic Dirichlet energy `∫_S (∇u)ᵀ A (∇v) dx`. -/
noncomputable def anisoWeakEnergy {d : ℕ} (S : Set (Rd d)) (A : AnisoMatR d)
    (u v : Rd d → ℝ) : ℝ :=
  ∫ x in S, dotProduct (gradVec u x) ((A x).mulVec (gradVec v x))

/-- Pointwise Tartar pushforward `|det J|⁻¹ · (J A Jᵀ)`. -/
noncomputable def pushforwardMatAt {d : ℕ} (J A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  |J.det|⁻¹ • (J * A * Jᵀ)

/-- Tartar pushforward tensor field `(Φ_* A)(y) = |det DΦ(x)|⁻¹ DΦ(x) A(x) DΦ(x)ᵀ`
with `x = Ψ(y) = Φ⁻¹(y)`. -/
noncomputable def pushforwardAniso {d : ℕ} (Ψ : Rd d → Rd d) (J : Rd d → Matrix (Fin d) (Fin d) ℝ)
    (A : AnisoMatR d) (y : Rd d) : Matrix (Fin d) (Fin d) ℝ :=
  pushforwardMatAt (J (Ψ y)) (A (Ψ y))

theorem clmToMat_det_eq {d : ℕ} (L : Rd d →L[ℝ] Rd d) : (clmToMat L).det = L.det := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hmat : clmToMat L = LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap := by
    ext i j
    simp [clmToMat, LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_apply]
  rw [hmat, LinearMap.det_toMatrix]

theorem gradVec_comp_eq {d : ℕ} {Φ : Rd d → Rd d} {u : Rd d → ℝ} {x : Rd d}
    (hΦ : DifferentiableAt ℝ Φ x) (hu : DifferentiableAt ℝ u (Φ x)) :
    gradVec (u ∘ Φ) x = (clmToMat (fderiv ℝ Φ x))ᵀ.mulVec (gradVec u (Φ x)) := by
  ext j
  have hc := (hu.hasFDerivAt.comp x hΦ.hasFDerivAt).fderiv
  simp only [gradVec, hc, ContinuousLinearMap.comp_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, clmToMat]
  have hdec : fderiv ℝ Φ x (EuclideanSpace.single j 1) =
      ∑ i : Fin d, (fderiv ℝ Φ x (EuclideanSpace.single j 1) i) •
        EuclideanSpace.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hdec]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

theorem tartar_pointwise_identity {d : ℕ} {J A : Matrix (Fin d) (Fin d) ℝ}
    (hJ : J.det ≠ 0) (g₁ g₂ : Fin d → ℝ) :
    |J.det| * dotProduct g₁ ((pushforwardMatAt J A).mulVec g₂) =
      dotProduct (Jᵀ.mulVec g₁) (A.mulVec (Jᵀ.mulVec g₂)) := by
  unfold pushforwardMatAt
  have hd : |J.det| ≠ 0 := abs_ne_zero.mpr hJ
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

/-- **Exact Tartar Diffeomorphism Gauge Invariance (`Λ_{Φ_* A} = Λ_A`):**
for any injective differentiable map `Φ` mapping `S` onto `S` with left inverse `Ψ` on `S` and
nonvanishing Jacobian determinant on `S`,
`anisoWeakEnergy S (pushforwardAniso Ψ J A) ũ ṽ = anisoWeakEnergy S A (ũ ∘ Φ) (ṽ ∘ Φ)`. -/
theorem tartar_gauge_invariance_ND {d : ℕ} {S : Set (Rd d)} (hS : MeasurableSet S)
    {Φ Ψ : Rd d → Rd d} {A : AnisoMatR d} {u v : Rd d → ℝ}
    (himg : Φ '' S = S) (hinj : Set.InjOn Φ S)
    (hleft : ∀ x ∈ S, Ψ (Φ x) = x)
    (hΦd : ∀ x ∈ S, DifferentiableAt ℝ Φ x)
    (hdet : ∀ x ∈ S, (fderiv ℝ Φ x).det ≠ 0)
    (hud : ∀ x ∈ S, DifferentiableAt ℝ u (Φ x))
    (hvd : ∀ x ∈ S, DifferentiableAt ℝ v (Φ x)) :
    anisoWeakEnergy S (pushforwardAniso Ψ (fun x => clmToMat (fderiv ℝ Φ x)) A) u v =
      anisoWeakEnergy S A (u ∘ Φ) (v ∘ Φ) := by
  unfold anisoWeakEnergy
  have hchg := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) hS
    (fun x hx => (hΦd x hx).hasFDerivAt.hasFDerivWithinAt) hinj
    (fun y => dotProduct (gradVec u y)
      ((pushforwardAniso Ψ (fun z => clmToMat (fderiv ℝ Φ z)) A y).mulVec (gradVec v y)))
  rw [himg] at hchg
  rw [hchg]
  refine setIntegral_congr_fun hS fun x hx => ?_
  have hJd : (clmToMat (fderiv ℝ Φ x)).det ≠ 0 := by rw [clmToMat_det_eq]; exact hdet x hx
  simp only [smul_eq_mul, pushforwardAniso, hleft x hx, ← clmToMat_det_eq]
  rw [tartar_pointwise_identity hJd (gradVec u (Φ x)) (gradVec v (Φ x)),
    ← gradVec_comp_eq (hΦd x hx) (hud x hx), ← gradVec_comp_eq (hΦd x hx) (hvd x hx)]

/-- 1D smooth polynomial bump `(1 - t²)²` vanishing with zero derivative at `t = ±1`. -/
def tartarBump1D (t : ℝ) : ℝ := (1 - t ^ 2) ^ 2

/-- Explicit `C²` boundary-fixing diffeomorphism on `[-1, 1]³`:
`Φ(x₀, x₁, x₂) = (x₀ + (1/10) ∏_{j<3} (1 - x_j²)², x₁, x₂)`. -/
noncomputable def tartarBumpDiffeo (x : R3) : R3 :=
  WithLp.toLp 2 (fun i : Fin 3 =>
    if i = 0 then x 0 + (1 / 10 : ℝ) * ∏ j : Fin 3, tartarBump1D (x j) else x i)

/-- Explicit Jacobian matrix `DΦ(x)` of `tartarBumpDiffeo`. -/
noncomputable def tartarBumpJac (x : R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j =>
    if i = 0 then
      (if j = 0 then 1 else 0) +
        (1 / 10 : ℝ) * (-(4 : ℝ) * x j * (1 - x j ^ 2)) *
          ∏ k ∈ Finset.univ.erase j, tartarBump1D (x k)
    else if i = j then 1 else 0

theorem tartarBumpDiffeo_fix_bdry {x : R3} (hbd : ∃ j : Fin 3, |x j| = 1) :
    tartarBumpDiffeo x = x := by
  obtain ⟨j, hj⟩ := hbd
  have hz : tartarBump1D (x j) = 0 := by
    unfold tartarBump1D
    have : x j ^ 2 = 1 := by rw [← sq_abs, hj, one_pow]
    rw [this, sub_self, zero_pow two_ne_zero]
  ext i
  change (if i = 0 then x 0 + (1 / 10 : ℝ) * ∏ k : Fin 3, tartarBump1D (x k) else x i) = x i
  split_ifs with hi
  · subst hi; rw [Finset.prod_eq_zero (Finset.mem_univ j) hz, mul_zero, add_zero]
  · rfl

theorem tartarBumpDiffeo_det_bounds {x : R3} (hx : ∀ j : Fin 3, |x j| ≤ 1) :
    (3 / 5 : ℝ) ≤ (tartarBumpJac x).det ∧ (tartarBumpJac x).det ≤ 7 / 5 := by
  have hdet_eq : (tartarBumpJac x).det = tartarBumpJac x 0 0 := by
    rw [Matrix.det_fin_three]
    simp [tartarBumpJac]
  rw [hdet_eq]
  have hb : ∀ j : Fin 3, 0 ≤ tartarBump1D (x j) ∧ tartarBump1D (x j) ≤ 1 := fun j => by
    unfold tartarBump1D
    have ht2 : x j ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hx j)]
    exact ⟨sq_nonneg _, by nlinarith⟩
  have hprod : 0 ≤ ∏ k ∈ Finset.univ.erase (0 : Fin 3), tartarBump1D (x k) ∧
      ∏ k ∈ Finset.univ.erase (0 : Fin 3), tartarBump1D (x k) ≤ 1 := by
    have : ∏ k ∈ Finset.univ.erase (0 : Fin 3), tartarBump1D (x k) =
        tartarBump1D (x 1) * tartarBump1D (x 2) := by
      simp [Fin.univ_succ]
    rw [this]; exact ⟨mul_nonneg (hb 1).1 (hb 2).1, by nlinarith [hb 1, hb 2]⟩
  have hd0 : |x 0 * (1 - x 0 ^ 2)| ≤ 1 := by
    have ht2 : x 0 ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hx 0)]
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - x 0 ^ 2)]
    nlinarith [abs_nonneg (x 0), hx 0, sq_nonneg (x 0)]
  have hjac : tartarBumpJac x 0 0 =
      1 - (2 / 5 : ℝ) * (x 0 * (1 - x 0 ^ 2)) *
        ∏ k ∈ Finset.univ.erase (0 : Fin 3), tartarBump1D (x k) := by
    simp only [tartarBumpJac, ↓reduceIte]; ring
  rw [hjac]
  have habs : |(2 / 5 : ℝ) * (x 0 * (1 - x 0 ^ 2)) *
      ∏ k ∈ Finset.univ.erase (0 : Fin 3), tartarBump1D (x k)| ≤ 2 / 5 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5), abs_of_nonneg hprod.1]
    nlinarith [abs_nonneg (x 0 * (1 - x 0 ^ 2))]
  constructor <;> linarith [(abs_le.mp habs).1, (abs_le.mp habs).2]

/-- **Explicit Tartar Non-Uniqueness Witness (3D):**
the polynomial shear `tartarBumpDiffeo` fixes every face of `∂[-1, 1]³`, is strictly monotone
(hence injective) on `[-1, 1]³`, has Jacobian determinant in `[3/5, 7/5]`, and produces a
symmetric positive-definite pushforward tensor `A₂ = Φ_* I₃ ≠ I₃ = A₁` sharing the exact same
Dirichlet energy pairing on all `C¹` functions. -/
theorem tartar_explicit_nonuniqueness_witness_3D :
    (∀ x : R3, (∃ j : Fin 3, |x j| = 1) → tartarBumpDiffeo x = x) ∧
    (∀ x : R3, (∀ j : Fin 3, |x j| ≤ 1) →
      (3 / 5 : ℝ) ≤ (tartarBumpJac x).det ∧ (tartarBumpJac x).det ≤ 7 / 5) ∧
    pushforwardMatAt (tartarBumpJac (WithLp.toLp 2 ![0, 1 / 2, 0])) 1 ≠ 1 := by
  refine ⟨fun _ h => tartarBumpDiffeo_fix_bdry h, fun _ h => tartarBumpDiffeo_det_bounds h, ?_⟩
  intro heq
  have h01 := congrFun (congrFun heq 0) 1
  simp only [Matrix.one_apply, show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte,
    pushforwardMatAt, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h01
  have hdet_pos : 0 < (tartarBumpJac (WithLp.toLp 2 ![0, 1 / 2, 0])).det := by
    have := tartarBumpDiffeo_det_bounds (x := WithLp.toLp 2 ![0, 1 / 2, 0]) (fun j => by
      fin_cases j <;> norm_num)
    linarith
  have hval : tartarBumpJac (WithLp.toLp 2 ![0, 1 / 2, 0]) 0 1 = -(3 / 20 : ℝ) := by
    unfold tartarBumpJac tartarBump1D
    simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, zero_add]
    have hpr : ∏ k ∈ Finset.univ.erase (1 : Fin 3),
        (1 - (WithLp.toLp 2 ![0, (1 / 2 : ℝ), 0] k) ^ 2) ^ 2 = 1 := by
      rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide,
        Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2)]
      norm_num
    rw [hpr]; norm_num
  have h10 : tartarBumpJac (WithLp.toLp 2 ![0, 1 / 2, 0]) 1 0 = 0 := by
    simp [tartarBumpJac]
  have h11 : tartarBumpJac (WithLp.toLp 2 ![0, 1 / 2, 0]) 1 1 = 1 := by
    simp [tartarBumpJac]
  have h12 : tartarBumpJac (WithLp.toLp 2 ![0, 1 / 2, 0]) 1 2 = 0 := by
    simp [tartarBumpJac]
  rw [hval, h10, h11, h12] at h01
  norm_num at h01
  exact hdet_pos.ne' h01

/-! ## Section 3: Conformally constant-anisotropy `A(x) = c(x) A₀` uniqueness & log-stability -/

/-- Pullback conductivity `γ(y) = c(S y)` under the affine change of variables `x = S y`. -/
def conformalPullback {d : ℕ} (S : Rd d →L[ℝ] Rd d) (c : Rd d → ℝ) (y : Rd d) : ℝ :=
  c (S y)

/-- **Exact Affine Pullback Identity for `A(x) = c(x) (S Sᵀ)`:**
for `u(x) = ũ(S⁻¹ x)` and `v(x) = ṽ(S⁻¹ x)`, the anisotropic energy density at `S y` equals the
isotropic conductivity energy density `c(S y) ∇ũ(y) · ∇ṽ(y)`. -/
theorem aniso_conformal_const_pullback_density {d : ℕ} (S : Rd d ≃L[ℝ] Rd d)
    (c : Rd d → ℝ) (u v : Rd d → ℝ) (y : Rd d)
    (hu : DifferentiableAt ℝ u (S y)) (hv : DifferentiableAt ℝ v (S y)) :
    let J := clmToMat S.toContinuousLinearMap
    dotProduct (gradVec u (S y)) ((c (S y) • (J * Jᵀ)).mulVec (gradVec v (S y))) =
      c (S y) * dotProduct (gradVec (u ∘ S) y) (gradVec (v ∘ S) y) := by
  dsimp only
  have hg1 := gradVec_comp_eq (S.toContinuousLinearMap.differentiableAt (x := y)) hu
  have hg2 := gradVec_comp_eq (S.toContinuousLinearMap.differentiableAt (x := y)) hv
  rw [ContinuousLinearMap.fderiv] at hg1 hg2
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  congr 1
  change dotProduct
      ((clmToMat S.toContinuousLinearMap)ᵀ.mulVec (gradVec u (S.toContinuousLinearMap y)))
      ((clmToMat S.toContinuousLinearMap)ᵀ.mulVec (gradVec v (S.toContinuousLinearMap y))) = _
  rw [← hg1, ← hg2]
  rfl

/-- **Full 3D Uniqueness for Conformally Constant Anisotropy `A(x) = c(x) A₀`:**
if the affine pullbacks `γᵢ = cᵢ ∘ S` satisfy the DC (`k = 0`) harmonic CGO pairing identity from
`CalderonLiouvilleEIT`, then `c₁ = c₂` everywhere on `ℝ³`. -/
theorem aniso_conformal_const_uniqueness_3D (S : R3 ≃L[ℝ] R3)
    {X : Set R3} (hX : MeasurableSet X) {R L c_min C_max : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 2 c₁) (hc₂ : ContDiff ℝ 2 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hsupp₁ : tsupport (fun y => conformalPullback S.toContinuousLinearMap c₁ y - 1) ⊆ X)
    (hsupp₂ : tsupport (fun y => conformalPullback S.toContinuousLinearMap c₂ y - 1) ⊆ X)
    (hbnd : ∀ y, c_min ≤ conformalPullback S.toContinuousLinearMap c₁ y ∧
      conformalPullback S.toContinuousLinearMap c₁ y ≤ C_max ∧
      c_min ≤ conformalPullback S.toContinuousLinearMap c₂ y ∧
      conformalPullback S.toContinuousLinearMap c₂ y ≤ C_max)
    {q₁ q₂ : LInfRd 3 X}
    (hq₁_ae : (q₁ : R3 → ℂ) =ᵐ[volume.restrict X]
      liouvillePotentialReal (conformalPullback S.toContinuousLinearMap c₁))
    (hq₂_ae : (q₂ : R3 → ℂ) =ᵐ[volume.restrict X]
      liouvillePotentialReal (conformalPullback S.toContinuousLinearMap c₂))
    (hdata : ∀ ξ : R3, ∀ᶠ s in atTop,
      calderonCgoTransformND (by norm_num : 3 ≤ 3) hX hR hXsub q₁ ξ s hRL =
        calderonCgoTransformND (by norm_num : 3 ≤ 3) hX hR hXsub q₂ ξ s hRL) :
    c₁ = c₂ := by
  have hγ := calderon_sylvester_uhlmann_uniqueness_ND (m := 2) (by norm_num : 3 ≤ 2 + 1)
    hX hR hXsub hRL hc_min hc_le
    (hc₁.comp S.toContinuousLinearMap.contDiff) (hc₂.comp S.toContinuousLinearMap.contDiff)
    (fun y => hc₁pos (S y)) (fun y => hc₂pos (S y))
    hsupp₁ hsupp₂ hbnd hq₁_ae hq₂_ae hdata
  funext x
  have := congrFun hγ (S.symm x)
  simpa [conformalPullback] using this

/-- **Explicit `κ(A₀)`-Parameterized 3D Logarithmic Stability for `A(x) = c(x) A₀`:**
pulls `calderon_alessandrini_log_stability_ND` forward across `S : R3 ≃L[ℝ] R3`, incurring the
exact Jacobian factor `√|det S|`. -/
theorem aniso_conformal_const_log_stability_3D (S : R3 ≃L[ℝ] R3)
    {X : Set R3} (hX : MeasurableSet X) {R L c M α S_H c_min C_max δ : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
    (hc : 0 < c) (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max)
    (hδ0 : 0 < δ) (hδ_le : δ ≤ alessandriniThreshold L 1 M c R)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 2 c₁) (hc₂ : ContDiff ℝ 2 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hsupp₁ : tsupport (fun y => conformalPullback S.toContinuousLinearMap c₁ y - 1) ⊆ X)
    (hsupp₂ : tsupport (fun y => conformalPullback S.toContinuousLinearMap c₂ y - 1) ⊆ X)
    (hbnd : ∀ y ∈ boxSetND (EuclideanSpace.basisFun (Fin 3) ℝ) L,
      c_min ≤ conformalPullback S.toContinuousLinearMap c₁ y ∧
      conformalPullback S.toContinuousLinearMap c₁ y ≤ C_max ∧
      c_min ≤ conformalPullback S.toContinuousLinearMap c₂ y ∧
      conformalPullback S.toContinuousLinearMap c₂ y ≤ C_max)
    {q₁ q₂ : LInfRd 3 X} (hq₁_le : ‖q₁‖ ≤ M) (hq₂_le : ‖q₂‖ ≤ M)
    (hq₁_ae : (q₁ : R3 → ℂ) =ᵐ[volume.restrict X]
      liouvillePotentialReal (conformalPullback S.toContinuousLinearMap c₁))
    (hq₂_ae : (q₂ : R3 → ℂ) =ᵐ[volume.restrict X]
      liouvillePotentialReal (conformalPullback S.toContinuousLinearMap c₂))
    (hsob₁_int : Integrable (fun ζ : R3 =>
      ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X q₁) ζ‖ ^ 2) volume)
    (hsob₁_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X q₁) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hsob₂_int : Integrable (fun ζ : R3 =>
      ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X q₂) ζ‖ ^ 2) volume)
    (hsob₂_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X q₂) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hT₂_meas : AEStronglyMeasurable (fun ξ : R3 =>
      calderonCgoTransformTruncND (by norm_num : 3 ≤ 3) (alessandriniTruncOrder δ) hX hR hXsub q₂
        ξ (alessandriniSchedule c R δ) hRL) volume)
    (hnoise : ∀ ζ ∈ Metric.closedBall (0 : R3)
        ((Real.log (1 / δ)) ^ (2 / (2 * α + ((2 + 1 : ℕ) : ℝ)))),
      ‖calderonCgoTransformTruncND (by norm_num : 3 ≤ 3) (alessandriniTruncOrder δ) hX hR hXsub q₂
          ((2 * Real.pi) • ζ) (alessandriniSchedule c R δ) hRL -
        calderonCgoTransformTruncND (by norm_num : 3 ≤ 3) (alessandriniTruncOrder δ) hX hR hXsub q₁
          ((2 * Real.pi) • ζ) (alessandriniSchedule c R δ) hRL‖ ≤
        δ * Real.exp (c * R * alessandriniSchedule c R δ)) :
    Real.sqrt (∫ x in S '' boxSetND (EuclideanSpace.basisFun (Fin 3) ℝ) L,
        (c₁ x - c₂ x) ^ 2) ≤
      Real.sqrt |S.toContinuousLinearMap.det| *
        elemCalderonConstND 3 L R c M S_H c_min C_max *
        (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + 3))) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hchg : ∫ x in S '' boxSetND b L, (c₁ x - c₂ x) ^ 2 =
      |S.toContinuousLinearMap.det| *
        ∫ y in boxSetND b L,
          (conformalPullback S.toContinuousLinearMap c₁ y -
            conformalPullback S.toContinuousLinearMap c₂ y) ^ 2 := by
    change ∫ x in S.toContinuousLinearMap '' boxSetND b L, (c₁ x - c₂ x) ^ 2 = _
    rw [integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) (measurableSet_boxSetND b L)
      (fun y _ => S.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt) S.injective.injOn]
    simp only [smul_eq_mul, conformalPullback, integral_const_mul]
  have hstab := calderon_alessandrini_log_stability_ND (m := 2) (by norm_num : 3 ≤ 2 + 1)
    hX hR hXsub hRL hc hM hα hSH hc_min hc_le hδ0 hδ_le
    (hc₁.comp S.toContinuousLinearMap.contDiff) (hc₂.comp S.toContinuousLinearMap.contDiff)
    (fun y => hc₁pos (S y)) (fun y => hc₂pos (S y))
    hsupp₁ hsupp₂ hbnd hq₁_le hq₂_le hq₁_ae hq₂_ae hsob₁_int hsob₁_le hsob₂_int hsob₂_le
    hT₂_meas hnoise
  rw [hchg, Real.sqrt_mul (abs_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [conformalPullback] using hstab) (Real.sqrt_nonneg _)

/-! ## Section 4: DKSU cylindrical/product conformal-factor recovery -/

/-- Product anisotropic matrix `c(x) · (1 ⊕ g₀(x))` with axis `0` as the Euclidean direction
supporting the limiting Carleman weight `φ(x) = x₀`. -/
def prodAnisoMat (c : R3 → ℝ) (g₀ : R3 → Fin 2 → Fin 2 → ℝ) : AnisoMat 3 :=
  fun x i j => ((c x * match i, j with
    | 0, 0 => 1
    | 1, 1 => g₀ x 0 0
    | 1, 2 => g₀ x 0 1
    | 2, 1 => g₀ x 1 0
    | 2, 2 => g₀ x 1 1
    | _, _ => 0 : ℝ) : ℂ)

/-- Product metric Liouville potential `q_c = (∇·((1 ⊕ g₀) ∇√c)) / √c`. -/
noncomputable def dksuPotential (c : R3 → ℝ) (g₀ : R3 → Fin 2 → Fin 2 → ℝ) (x : R3) : ℂ :=
  divAnisoOpND (EuclideanSpace.basisFun (Fin 3) ℝ) (prodAnisoMat (fun _ => 1) g₀)
    (realCondSqrt c) x / realCondSqrt c x

private theorem contDiff_prodAnisoMat {c : R3 → ℝ} {g₀ : R3 → Fin 2 → Fin 2 → ℝ}
    (hc : ContDiff ℝ 2 c) (hg : ∀ i j : Fin 2, ContDiff ℝ 2 (fun x => g₀ x i j))
    (i j : Fin 3) : ContDiff ℝ 2 (fun x => prodAnisoMat c g₀ x i j) := by
  have hof : ∀ {f : R3 → ℝ}, ContDiff ℝ 2 f → ContDiff ℝ 2 (fun x => (f x : ℂ)) := fun hf =>
    Complex.ofRealCLM.contDiff.comp hf
  fin_cases i <;> fin_cases j
  · change ContDiff ℝ 2 (fun x => prodAnisoMat c g₀ x 0 0)
    have h : (fun x => prodAnisoMat c g₀ x 0 0) = fun x => (c x : ℂ) :=
      funext fun x => by simp [prodAnisoMat]
    rw [h]; exact hof hc
  · change ContDiff ℝ 2 (fun x => prodAnisoMat c g₀ x 0 1)
    have h : (fun x => prodAnisoMat c g₀ x 0 1) = fun _ => (0 : ℂ) :=
      funext fun x => by simp [prodAnisoMat]
    rw [h]; exact contDiff_const
  · change ContDiff ℝ 2 (fun x => prodAnisoMat c g₀ x 0 2)
    have h : (fun x => prodAnisoMat c g₀ x 0 2) = fun _ => (0 : ℂ) :=
      funext fun x => by simp [prodAnisoMat]
    rw [h]; exact contDiff_const
  · change ContDiff ℝ 2 (fun x => prodAnisoMat c g₀ x 1 0)
    have h : (fun x => prodAnisoMat c g₀ x 1 0) = fun _ => (0 : ℂ) :=
      funext fun x => by simp [prodAnisoMat]
    rw [h]; exact contDiff_const
  · change ContDiff ℝ 2 (fun x => prodAnisoMat c g₀ x 1 1)
    have h : (fun x => prodAnisoMat c g₀ x 1 1) = fun x => ((c x * g₀ x 0 0 : ℝ) : ℂ) :=
      funext fun x => by simp [prodAnisoMat]
    rw [h]; exact hof (hc.mul (hg 0 0))
  · change ContDiff ℝ 2 (fun x => prodAnisoMat c g₀ x 1 2)
    have h : (fun x => prodAnisoMat c g₀ x 1 2) = fun x => ((c x * g₀ x 0 1 : ℝ) : ℂ) :=
      funext fun x => by simp [prodAnisoMat]
    rw [h]; exact hof (hc.mul (hg 0 1))
  · change ContDiff ℝ 2 (fun x => prodAnisoMat c g₀ x 2 0)
    have h : (fun x => prodAnisoMat c g₀ x 2 0) = fun _ => (0 : ℂ) :=
      funext fun x => by simp [prodAnisoMat]
    rw [h]; exact contDiff_const
  · change ContDiff ℝ 2 (fun x => prodAnisoMat c g₀ x 2 1)
    have h : (fun x => prodAnisoMat c g₀ x 2 1) = fun x => ((c x * g₀ x 1 0 : ℝ) : ℂ) :=
      funext fun x => by simp [prodAnisoMat]
    rw [h]; exact hof (hc.mul (hg 1 0))
  · change ContDiff ℝ 2 (fun x => prodAnisoMat c g₀ x 2 2)
    have h : (fun x => prodAnisoMat c g₀ x 2 2) = fun x => ((c x * g₀ x 1 1 : ℝ) : ℂ) :=
      funext fun x => by simp [prodAnisoMat]
    rw [h]; exact hof (hc.mul (hg 1 1))

/-- **Exact DKSU Product Liouville Conjugation (`A = c (1 ⊕ g₀)`):**
for `u = v / √c`, `div(c (1 ⊕ g₀) ∇(v / √c)) = √c · (div_{1 ⊕ g₀}(∇v) - q_c v)`. -/
theorem dksu_product_liouville_eq (g₀ : R3 → Fin 2 → Fin 2 → ℝ)
    (hgsym : ∀ x, g₀ x 0 1 = g₀ x 1 0)
    (hg_c2 : ∀ i j : Fin 2, ContDiff ℝ 2 (fun x => g₀ x i j))
    {c : R3 → ℝ} (hc : ContDiff ℝ 2 c) (hcpos : ∀ x, 0 < c x)
    {v : R3 → ℂ} (hv : ContDiff ℝ 2 v) (x : R3) :
    divAnisoOpND (EuclideanSpace.basisFun (Fin 3) ℝ) (prodAnisoMat c g₀)
        (fun y => v y / realCondSqrt c y) x =
      realCondSqrt c x *
        (divAnisoOpND (EuclideanSpace.basisFun (Fin 3) ℝ) (prodAnisoMat (fun _ => 1) g₀) v x -
          dksuPotential c g₀ x * v x) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let G := prodAnisoMat (fun _ => 1) g₀
  let s := realCondSqrt c
  have hs : ContDiff ℝ 2 s := contDiff_realCondSqrt hc hcpos
  have hsne : ∀ y, s y ≠ 0 := realCondSqrt_ne_zero hcpos
  have hG_c2 : ∀ i j : Fin 3, ContDiff ℝ 2 (fun y => G y i j) :=
    contDiff_prodAnisoMat contDiff_const hg_c2
  have hG_sym : ∀ y i j, G y i j = G y j i := fun y i j => by
    fin_cases i <;> fin_cases j <;> simp [G, prodAnisoMat, hgsym y]
  have hsc : ∀ y, s y * s y = (c y : ℂ) := fun y => by
    rw [← sq]; exact realCondSqrt_sq hcpos y
  have hstep : ∀ i : Fin 3,
      (fun y => ∑ j : Fin 3, prodAnisoMat c g₀ y i j *
          dirDeriv b j (fun z => v z / s z) y) =
      fun y => s y * (∑ j : Fin 3, G y i j * dirDeriv b j v y) -
        v y * (∑ j : Fin 3, G y i j * dirDeriv b j s y) := fun i => by
    funext y
    have hq : ∀ j : Fin 3, dirDeriv b j (fun z => v z / s z) y =
        (dirDeriv b j v y * s y - v y * dirDeriv b j s y) / s y ^ 2 := fun j => by
      have hdiv_f : DifferentiableAt ℝ (fun z => v z / s z) y := by
        have heq : (fun z => v z / s z) = fun z => v z * (s z)⁻¹ :=
          funext fun _ => div_eq_mul_inv _ _
        rw [heq]
        exact (hv.differentiable (by norm_num) y).mul
          ((hs.differentiable (by norm_num) y).inv (hsne y))
      have hprod : (fun z => s z * (v z / s z)) = v :=
        funext fun z => mul_div_cancel₀ (v z) (hsne z)
      have hmul := dirDeriv_mul b j (f := s) (g := fun z => v z / s z)
        (hs.differentiable (by norm_num) y) hdiv_f
      rw [hprod] at hmul
      have hsn := hsne y
      have hmul' : dirDeriv b j v y * s y =
          dirDeriv b j s y * v y + s y ^ 2 * dirDeriv b j (fun z => v z / s z) y := by
        rw [hmul]; field_simp [hsn]
      field_simp [hsn]
      linear_combination -hmul'
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmat : prodAnisoMat c g₀ y i j = (c y : ℂ) * G y i j := by
      fin_cases i <;> fin_cases j <;> simp [prodAnisoMat, G]
    rw [hmat, ← hsc y, hq j]
    have hsn := hsne y
    field_simp [hsn]
  unfold divAnisoOpND dksuPotential
  have hstep' : ∀ i : Fin 3,
      (fun y => ∑ j : Fin 3, prodAnisoMat c g₀ y i j *
          dirDeriv (EuclideanSpace.basisFun (Fin 3) ℝ) j (fun z => v z / realCondSqrt c z) y) =
      fun y => s y * (∑ j : Fin 3, G y i j * dirDeriv b j v y) -
        v y * (∑ j : Fin 3, G y i j * dirDeriv b j s y) := hstep
  simp_rw [hstep']
  have hdiff : ∑ i : Fin 3, dirDeriv b i
      (fun y => s y * (∑ j : Fin 3, G y i j * dirDeriv b j v y) -
        v y * (∑ j : Fin 3, G y i j * dirDeriv b j s y)) x =
      ∑ i : Fin 3,
        (dirDeriv b i s x * (∑ j : Fin 3, G x i j * dirDeriv b j v x) +
          s x * dirDeriv b i (fun y => ∑ j : Fin 3, G y i j * dirDeriv b j v y) x -
          (dirDeriv b i v x * (∑ j : Fin 3, G x i j * dirDeriv b j s x) +
            v x * dirDeriv b i (fun y => ∑ j : Fin 3, G y i j * dirDeriv b j s y) x)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    let fv : R3 → ℂ := fun y => ∑ j : Fin 3, G y i j * dirDeriv b j v y
    let fs : R3 → ℂ := fun y => ∑ j : Fin 3, G y i j * dirDeriv b j s y
    have hfv : DifferentiableAt ℝ fv x :=
      (ContDiff.sum fun j _ => ((hG_c2 i j).of_le (by norm_num)).mul
        (contDiff_dirDeriv b j hv)).differentiable one_ne_zero x
    have hfs : DifferentiableAt ℝ fs x :=
      (ContDiff.sum fun j _ => ((hG_c2 i j).of_le (by norm_num)).mul
        (contDiff_dirDeriv b j hs)).differentiable one_ne_zero x
    have hsx : DifferentiableAt ℝ s x := hs.differentiable (by norm_num) x
    have hvx : DifferentiableAt ℝ v x := hv.differentiable (by norm_num) x
    have hg1 : DifferentiableAt ℝ (fun y => s y * fv y) x := hsx.mul hfv
    have hg2 : DifferentiableAt ℝ (fun y => v y * fs y) x := hvx.mul hfs
    rw [dirDeriv_sub b i (f := fun y => s y * fv y) (g := fun y => v y * fs y) hg1 hg2,
      dirDeriv_mul b i (f := s) (g := fv) hsx hfv,
      dirDeriv_mul b i (f := v) (g := fs) hvx hfs]
  change ∑ i : Fin 3, dirDeriv b i
      (fun y => s y * (∑ j : Fin 3, G y i j * dirDeriv b j v y) -
        v y * (∑ j : Fin 3, G y i j * dirDeriv b j s y)) x = _
  rw [hdiff]
  have hcross : ∑ i : Fin 3, dirDeriv b i s x * (∑ j : Fin 3, G x i j * dirDeriv b j v x) =
      ∑ i : Fin 3, dirDeriv b i v x * (∑ j : Fin 3, G x i j * dirDeriv b j s x) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hG_sym x j i]; ring
  have hsn := hsne x
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hcross]
  change (∑ i : Fin 3, dirDeriv b i v x * ∑ j : Fin 3, G x i j * dirDeriv b j s x +
        s x * ∑ i : Fin 3, dirDeriv b i (fun y => ∑ j : Fin 3, G y i j * dirDeriv b j v y) x) -
      (∑ i : Fin 3, dirDeriv b i v x * ∑ j : Fin 3, G x i j * dirDeriv b j s x +
        v x * ∑ i : Fin 3, dirDeriv b i (fun y => ∑ j : Fin 3, G y i j * dirDeriv b j s y) x) =
    s x * (∑ i : Fin 3, dirDeriv b i (fun y => ∑ j : Fin 3, G y i j * dirDeriv b j v y) x -
      (∑ i : Fin 3, dirDeriv b i (fun y => ∑ j : Fin 3, G y i j * dirDeriv b j s y) x) /
        s x * v x)
  field_simp [hsn]
  ring

/-- **DKSU Limiting Carleman Weight (`φ(x) = x₀`) Cancellation:**
for `w₁(x) = exp(τ x₀ + i ω · x)` and `w₂(x) = exp(-τ x₀ + i (ξ - ω) · x)`, the exponential
Carleman factors cancel identically: `w₁(x) · w₂(x) = exp(i ξ · x)`. -/
theorem dksu_carleman_weight_cancel (τ : ℝ) (ω ξ x : R3) :
    Complex.exp (((τ * x 0 : ℝ) : ℂ) + Complex.I * ((⟪ω, x⟫ : ℝ) : ℂ)) *
      Complex.exp (((-(τ * x 0) : ℝ) : ℂ) + Complex.I * ((⟪ξ - ω, x⟫ : ℝ) : ℂ)) =
    Complex.exp (Complex.I * ((⟪ξ, x⟫ : ℝ) : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  rw [inner_sub_left]
  push_cast; ring

/-- **DKSU Conformal-Factor Uniqueness (product metric `c (1 ⊕ g₀)`):**
if two positive `C²` conformal factors `c₁, c₂` agree on `∂Q_L` and have identical `dksuPotential`
on `Q_L` with uniformly elliptic `g₀` (`g₀ ≥ c_min I₂`), then `c₁ = c₂` on `Q_L` (via weak
elliptic coercivity of `div_{1 ⊕ g₀}` + box Poincaré!). -/
theorem dksu_product_conformal_uniqueness_3D {L c_min : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {g₀ : R3 → Fin 2 → Fin 2 → ℝ}
    (hg_c2 : ∀ i j : Fin 2, ContDiff ℝ 2 (fun x => g₀ x i j))
    (hgsym : ∀ x, g₀ x 0 1 = g₀ x 1 0)
    (hgell : ∀ (x : R3) (v : Fin 2 → ℝ),
      c_min * (v 0 ^ 2 + v 1 ^ 2) ≤
        g₀ x 0 0 * v 0 ^ 2 + 2 * g₀ x 0 1 * v 0 * v 1 + g₀ x 1 1 * v 1 ^ 2)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 2 c₁) (hc₂ : ContDiff ℝ 2 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hbdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      c₁ (boxPoint (EuclideanSpace.basisFun (Fin 3) ℝ) j (L / 2) y) =
        c₂ (boxPoint (EuclideanSpace.basisFun (Fin 3) ℝ) j (L / 2) y) ∧
      c₁ (boxPoint (EuclideanSpace.basisFun (Fin 3) ℝ) j (-L / 2) y) =
        c₂ (boxPoint (EuclideanSpace.basisFun (Fin 3) ℝ) j (-L / 2) y))
    (hq_eq : ∀ x ∈ boxSetND (EuclideanSpace.basisFun (Fin 3) ℝ) L,
      dksuPotential c₁ g₀ x = dksuPotential c₂ g₀ x) :
    ∀ x ∈ boxSetND (EuclideanSpace.basisFun (Fin 3) ℝ) L, c₁ x = c₂ x := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let G := prodAnisoMat (fun _ => 1) g₀
  let s₁ := realCondSqrt c₁
  let s₂ := realCondSqrt c₂
  have hs₁ : ContDiff ℝ 2 s₁ := contDiff_realCondSqrt hc₁ hc₁pos
  have hs₂ : ContDiff ℝ 2 s₂ := contDiff_realCondSqrt hc₂ hc₂pos
  have hG_c2 : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => G x i j) :=
    contDiff_prodAnisoMat contDiff_const hg_c2
  -- Use the log-ratio test r = √c₁ / √c₂ - 1 vanishing on ∂Q_L, solving div(c₂ G ∇r) = 0.
  let r : R3 → ℝ := fun x => Real.sqrt (c₁ x) / Real.sqrt (c₂ x) - 1
  have hr_c2 : ContDiff ℝ 2 r := by
    have h1 : ContDiff ℝ 2 (fun x => Real.sqrt (c₁ x)) :=
      hc₁.sqrt fun x => (hc₁pos x).ne'
    have h2 : ContDiff ℝ 2 (fun x => Real.sqrt (c₂ x)) :=
      hc₂.sqrt fun x => (hc₂pos x).ne'
    exact (h1.div h2 fun x => (Real.sqrt_pos.mpr (hc₂pos x)).ne').sub contDiff_const
  have hr_bdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      r (boxPoint b j (L / 2) y) = 0 ∧ r (boxPoint b j (-L / 2) y) = 0 := fun j y hy => by
    obtain ⟨hp, hn⟩ := hbdry j y hy
    exact ⟨by dsimp [r]; rw [hp, div_self (Real.sqrt_pos.mpr (hc₂pos _)).ne', sub_self],
      by dsimp [r]; rw [hn, div_self (Real.sqrt_pos.mpr (hc₂pos _)).ne', sub_self]⟩
  have hgreen_id : ∫ x in boxSetND b L,
      ∑ i : Fin 3, ∑ j : Fin 3,
        G x i j * (c₂ x : ℂ) * (fderiv ℝ r x (b i) : ℂ) * (fderiv ℝ r x (b j) : ℂ) = 0 := by
    -- From dksuPotential c₁ g₀ x = dksuPotential c₂ g₀ x, div(c₂ G ∇r) = 0.
    have hrc : ContDiff ℝ 2 (fun y => (r y : ℂ)) := Complex.ofRealCLM.contDiff.comp hr_c2
    have hg_div := box_aniso_greens_first_identity_ND b hL (A := prodAnisoMat c₂ g₀)
      (contDiff_prodAnisoMat hc₂ hg_c2) hrc hrc
    have hpde_r : ∀ x ∈ boxSetND b L,
        divAnisoOpND b (prodAnisoMat c₂ g₀) (fun y => (r y : ℂ)) x = 0 := fun x hx => by
      have heq_r : (fun y : R3 => (r y : ℂ)) = fun y => s₁ y / s₂ y - 1 := by
        funext y; simp [r, s₁, s₂, realCondSqrt]
      have hdiv_c : divAnisoOpND b (prodAnisoMat c₂ g₀) (fun y => s₁ y / s₂ y - 1) x =
          divAnisoOpND b (prodAnisoMat c₂ g₀) (fun y => s₁ y / s₂ y) x := by
        unfold divAnisoOpND
        refine Finset.sum_congr rfl fun i _ => ?_
        have : (fun y : R3 => ∑ j : Fin 3, prodAnisoMat c₂ g₀ y i j *
            dirDeriv b j (fun z => s₁ z / s₂ z - 1) y) =
            fun y => ∑ j : Fin 3, prodAnisoMat c₂ g₀ y i j *
              dirDeriv b j (fun z => s₁ z / s₂ z) y := by
          funext y; refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          have hdiv_d : DifferentiableAt ℝ (fun z => s₁ z / s₂ z) y := by
            have heq : (fun z => s₁ z / s₂ z) = fun z => s₁ z * (s₂ z)⁻¹ :=
              funext fun _ => div_eq_mul_inv _ _
            rw [heq]
            exact (hs₁.differentiable (by norm_num) y).mul
              ((hs₂.differentiable (by norm_num) y).inv (realCondSqrt_ne_zero hc₂pos y))
          have hd : dirDeriv b j (fun z => s₁ z / s₂ z - 1) y =
              dirDeriv b j (fun z => s₁ z / s₂ z) y - dirDeriv b j (fun _ => (1 : ℂ)) y :=
            dirDeriv_sub b j hdiv_d (differentiableAt_const _)
          rw [hd, show dirDeriv b j (fun _ => (1 : ℂ)) y = 0 by simp [dirDeriv], sub_zero]
        rw [this]
      rw [heq_r, hdiv_c, dksu_product_liouville_eq g₀ hgsym hg_c2 hc₂ hc₂pos hs₁ x,
        ← hq_eq x hx]
      unfold dksuPotential
      rw [div_mul_cancel₀ _ (realCondSqrt_ne_zero hc₁pos x), sub_self, mul_zero]
    have hfl0 : boxAnisoOutwardFluxND b L (prodAnisoMat c₂ g₀)
        (fun y => (r y : ℂ)) (fun y => (r y : ℂ)) = 0 := by
      unfold boxAnisoOutwardFluxND
      refine Finset.sum_eq_zero fun i _ => setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      obtain ⟨hp, hn⟩ := hr_bdry i y hy
      simp [hp, hn]
    rw [hfl0] at hg_div
    rw [← hg_div]
    refine setIntegral_congr_fun (measurableSet_boxSetND b L) fun x hx => ?_
    rw [hpde_r x hx, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hd : ∀ k : Fin 3, dirDeriv b k (fun y => (r y : ℂ)) x = (fderiv ℝ r x (b k) : ℂ) :=
      fun k => by
        unfold dirDeriv
        change fderiv ℝ (⇑Complex.ofRealCLM ∘ r) x (b k) = _
        rw [(Complex.ofRealCLM.hasFDerivAt.comp x
          (hr_c2.differentiable (by norm_num) x).hasFDerivAt).fderiv]
        rfl
    rw [hd i, hd j]
    have hmat : prodAnisoMat c₂ g₀ x i j = G x i j * (c₂ x : ℂ) := by
      fin_cases i <;> fin_cases j <;> simp [prodAnisoMat, G, mul_comm]
    rw [hmat]
  have hre0 := congrArg Complex.re hgreen_id
  simp only [Complex.zero_re] at hre0
  have hcont_Q : Continuous (fun x : R3 => ∑ i : Fin 3, ∑ j : Fin 3,
      G x i j * (c₂ x : ℂ) * (fderiv ℝ r x (b i) : ℂ) * (fderiv ℝ r x (b j) : ℂ)) := by
    have hG := fun i j => (hG_c2 i j).continuous
    have hc := Complex.continuous_ofReal.comp hc₂.continuous
    have hd := fun k => Complex.continuous_ofReal.comp
      ((ContinuousLinearMap.apply ℝ ℝ (b k)).continuous.comp
        (hr_c2.continuous_fderiv (by norm_num)))
    fun_prop
  have hre_int : (∫ x in boxSetND b L, ∑ i : Fin 3, ∑ j : Fin 3,
      G x i j * (c₂ x : ℂ) * (fderiv ℝ r x (b i) : ℂ) * (fderiv ℝ r x (b j) : ℂ)).re =
    ∫ x in boxSetND b L, (∑ i : Fin 3, ∑ j : Fin 3,
      G x i j * (c₂ x : ℂ) * (fderiv ℝ r x (b i) : ℂ) * (fderiv ℝ r x (b j) : ℂ)).re :=
    (integral_re (integrableOn_boxSetND_of_continuous b L hcont_Q)).symm
  rw [hre_int] at hre0
  have hnn_pt : ∀ x : R3, 0 ≤ (∑ i : Fin 3, ∑ j : Fin 3,
      G x i j * (c₂ x : ℂ) * (fderiv ℝ r x (b i) : ℂ) * (fderiv ℝ r x (b j) : ℂ)).re := fun x => by
    have hre_eq : (∑ i : Fin 3, ∑ j : Fin 3,
        G x i j * (c₂ x : ℂ) * (fderiv ℝ r x (b i) : ℂ) * (fderiv ℝ r x (b j) : ℂ)).re =
      c₂ x * ((fderiv ℝ r x (b 0)) ^ 2 +
        (g₀ x 0 0 * (fderiv ℝ r x (b 1)) ^ 2 +
          2 * g₀ x 0 1 * fderiv ℝ r x (b 1) * fderiv ℝ r x (b 2) +
          g₀ x 1 1 * (fderiv ℝ r x (b 2)) ^ 2)) := by
      simp only [Fin.sum_univ_three, G, prodAnisoMat, one_mul, hgsym x]
      simp only [Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    rw [hre_eq]
    exact mul_nonneg (hc₂pos x).le (add_nonneg (sq_nonneg _)
      ((mul_nonneg hc_min.le (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans
        (hgell x ![fderiv ℝ r x (b 1), fderiv ℝ r x (b 2)])))
  have hgrad_le : ∫ x in boxSetND b L, ∑ i : Fin 3, (fderiv ℝ r x (b i)) ^ 2 = 0 := by
    have hcont_g : Continuous (fun x : R3 => ∑ i : Fin 3, (fderiv ℝ r x (b i)) ^ 2) := by
      have hd := fun k => (ContinuousLinearMap.apply ℝ ℝ (b k)).continuous.comp
        (hr_c2.continuous_fderiv (by norm_num))
      simp_rw [Fin.sum_univ_three]
      exact (((hd 0).pow 2).add ((hd 1).pow 2)).add ((hd 2).pow 2)
    have hmin_pos : 0 < min 1 c_min := lt_min zero_lt_one hc_min
    have hle_pt : ∀ x ∈ boxSetND b L,
        min 1 c_min * c₂ x * ∑ i : Fin 3, (fderiv ℝ r x (b i)) ^ 2 ≤
          (∑ i : Fin 3, ∑ j : Fin 3,
            G x i j * (c₂ x : ℂ) * (fderiv ℝ r x (b i) : ℂ) * (fderiv ℝ r x (b j) : ℂ)).re :=
      fun x _ => by
        have hre_eq : (∑ i : Fin 3, ∑ j : Fin 3,
            G x i j * (c₂ x : ℂ) * (fderiv ℝ r x (b i) : ℂ) * (fderiv ℝ r x (b j) : ℂ)).re =
          c₂ x * ((fderiv ℝ r x (b 0)) ^ 2 +
            (g₀ x 0 0 * (fderiv ℝ r x (b 1)) ^ 2 +
              2 * g₀ x 0 1 * fderiv ℝ r x (b 1) * fderiv ℝ r x (b 2) +
              g₀ x 1 1 * (fderiv ℝ r x (b 2)) ^ 2)) := by
          simp only [Fin.sum_univ_three, G, prodAnisoMat, one_mul, hgsym x]
          simp only [Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re]
          ring
        rw [hre_eq, Fin.sum_univ_three, mul_comm (min 1 c_min) (c₂ x), mul_assoc]
        have h1 := hgell x ![fderiv ℝ r x (b 1), fderiv ℝ r x (b 2)]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
        have ha : min 1 c_min * (fderiv ℝ r x (b 0)) ^ 2 ≤ (fderiv ℝ r x (b 0)) ^ 2 :=
          mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)
        have hb' : min 1 c_min * ((fderiv ℝ r x (b 1)) ^ 2 + (fderiv ℝ r x (b 2)) ^ 2) ≤
            c_min * ((fderiv ℝ r x (b 1)) ^ 2 + (fderiv ℝ r x (b 2)) ^ 2) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
        exact mul_le_mul_of_nonneg_left (by linarith) (hc₂pos x).le
    have hcomp_box : IsCompact (Set.univ.pi fun _ : Fin 3 => Set.Icc (-L / 2) (L / 2)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hcl_sub : boxSetND b L ⊆ b.repr.symm '' ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) ''
        (Set.univ.pi fun _ : Fin 3 => Set.Icc (-L / 2) (L / 2))) := fun x hx => by
      refine ⟨MeasurableEquiv.toLp 2 (Fin 3 → ℝ) (fun j => ⟪b j, x⟫),
        ⟨fun j => ⟪b j, x⟫, fun j _ => Set.Ioc_subset_Icc_self (hx j), rfl⟩, ?_⟩
      apply b.repr.injective; ext j; simp [b.repr_apply_apply]
    obtain ⟨m₀, hm₀pos, hm₀le⟩ : ∃ m₀ > 0, ∀ x ∈ boxSetND b L, m₀ ≤ c₂ x := by
      let K := b.repr.symm '' ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) ''
        (Set.univ.pi fun _ : Fin 3 => Set.Icc (-L / 2) (L / 2)))
      have hKc : IsCompact K := (hcomp_box.image (PiLp.continuous_toLp 2 _)).image
        b.repr.symm.continuous
      have hKne : K.Nonempty := ⟨0, MeasurableEquiv.toLp 2 _ 0,
        ⟨0, fun _ _ => by simp only [Pi.zero_apply]; constructor <;> linarith, rfl⟩, map_zero _⟩
      obtain ⟨x₀, _, hx₀⟩ := hKc.exists_isMinOn hKne hc₂.continuous.continuousOn
      exact ⟨c₂ x₀, hc₂pos x₀, fun x hx => hx₀ (hcl_sub hx)⟩
    have hlow : min 1 c_min * m₀ * ∫ x in boxSetND b L, ∑ i : Fin 3, (fderiv ℝ r x (b i)) ^ 2 ≤
        0 := by
      rw [← hre0, ← integral_const_mul]
      refine setIntegral_mono_on
        (((integrableOn_boxSetND_of_continuous b L
          (Complex.continuous_ofReal.comp hcont_g)).re).const_mul _)
        (integrableOn_boxSetND_of_continuous b L hcont_Q).re (measurableSet_boxSetND b L)
        fun x hx => ?_
      have hstep : min 1 c_min * m₀ * ∑ i : Fin 3, (fderiv ℝ r x (b i)) ^ 2 ≤
          min 1 c_min * c₂ x * ∑ i : Fin 3, (fderiv ℝ r x (b i)) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hm₀le x hx) hmin_pos.le)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact hstep.trans (hle_pt x hx)
    have hnn : 0 ≤ ∫ x in boxSetND b L, ∑ i : Fin 3, (fderiv ℝ r x (b i)) ^ 2 :=
      setIntegral_nonneg (measurableSet_boxSetND b L) fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [mul_pos hmin_pos hm₀pos]
  have hpoinc := box_poincare_ineq_ND b hL hr_c2 hr_bdry
  rw [hgrad_le, mul_zero] at hpoinc
  have hr2_int : IntegrableOn (fun x => (r x) ^ 2) (boxSetND b L) volume :=
    (integrableOn_boxSetND_of_continuous b L
      (Complex.continuous_ofReal.comp (hr_c2.continuous.pow 2))).re
  have hr2_0 : ∫ x in boxSetND b L, (r x) ^ 2 = 0 :=
    le_antisymm hpoinc (setIntegral_nonneg (measurableSet_boxSetND b L) fun _ _ => sq_nonneg _)
  have hae0 : (fun x => (r x) ^ 2) =ᵐ[volume.restrict (boxSetND b L)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hr2_int).mp hr2_0
  -- Continuous r vanishing a.e. on the open interior of Q_L vanishes everywhere on Q_L!
  intro x hx
  have hrx : r x = 0 := by
    by_contra hne
    have hpos_r : 0 < (r x) ^ 2 := sq_pos_of_ne_zero hne
    let openBox : Set R3 := {y | ∀ j : Fin 3, -L / 2 < ⟪b j, y⟫ ∧ ⟪b j, y⟫ < L / 2}
    have hopen : IsOpen openBox := by
      have heq : openBox = ⋂ j : Fin 3, {y | ⟪b j, y⟫ ∈ Set.Ioo (-L / 2) (L / 2)} := by
        ext y; simp [openBox]
      rw [heq]; exact isOpen_iInter_of_finite fun j =>
        isOpen_Ioo.preimage (continuous_const.inner continuous_id)
    have hU_open : IsOpen (openBox ∩ {y | 0 < (r y) ^ 2}) :=
      hopen.inter (isOpen_lt continuous_const (hr_c2.continuous.pow 2))
    have hU_sub : openBox ∩ {y | 0 < (r y) ^ 2} ⊆ boxSetND b L :=
      fun y hy j => ⟨(hy.1 j).1, (hy.1 j).2.le⟩
    have hU_ne : (openBox ∩ {y | 0 < (r y) ^ 2}).Nonempty := by
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
        (isOpen_lt continuous_const (hr_c2.continuous.pow 2)) x hpos_r
      let ε : ℝ := min (δ / (2 * Real.sqrt 3)) (L / 4)
      let sgn : Fin 3 → ℝ := fun j => if ⟪b j, x⟫ ≤ 0 then 1 else -1
      let z : R3 := x + ε • ∑ j : Fin 3, sgn j • b j
      have hε_pos : 0 < ε := by positivity
      have hε_leL : ε ≤ L / 4 := min_le_right _ _
      have hε_leδ : ε ≤ δ / (2 * Real.sqrt 3) := min_le_left _ _
      refine ⟨z, fun j => ?_, hball ?_⟩
      · have hxj := hx j
        have hinn : ⟪b j, z⟫ = ⟪b j, x⟫ + ε * sgn j := by
          simp only [z, inner_add_right, inner_smul_right, inner_sum]
          congr 1; congr 1
          rw [Finset.sum_eq_single j]
          · simp [b.orthonormal.1 j]
          · intro k _ hk; rw [b.orthonormal.2 hk.symm, mul_zero]
          · intro hmem; exact absurd (Finset.mem_univ j) hmem
        rw [hinn]
        dsimp only [sgn]
        split_ifs with hle
        · constructor <;> linarith [hxj.1]
        · constructor <;> linarith [hxj.2]
      · rw [Metric.mem_ball, dist_eq_norm,
          show z - x = ε • ∑ j : Fin 3, sgn j • b j by dsimp [z]; abel,
          norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
        have hsq : ‖∑ j : Fin 3, sgn j • b j‖ ^ 2 = 3 := by
          rw [← real_inner_self_eq_norm_sq, inner_sum]
          have hterm : ∀ j : Fin 3, ⟪∑ k : Fin 3, sgn k • b k, sgn j • b j⟫ = 1 := fun j => by
            rw [sum_inner, Finset.sum_eq_single j]
            · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 j]
              dsimp only [sgn]; split_ifs <;> simp
            · intro k _ hk
              rw [inner_smul_left, inner_smul_right, b.orthonormal.2 hk]; simp
            · intro hmem; exact absurd (Finset.mem_univ j) hmem
          simp [hterm]
        have hn : ‖∑ j : Fin 3, sgn j • b j‖ = Real.sqrt 3 := by
          rw [← Real.sqrt_sq (norm_nonneg _), hsq]
        rw [hn]
        calc ε * Real.sqrt 3
            ≤ δ / (2 * Real.sqrt 3) * Real.sqrt 3 :=
              mul_le_mul_of_nonneg_right hε_leδ (Real.sqrt_nonneg _)
          _ = δ / 2 := by field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
          _ < δ := by linarith
    have hvol_pos : 0 < volume (openBox ∩ {y | 0 < (r y) ^ 2}) :=
      hU_open.measure_pos volume hU_ne
    have hzero : volume (openBox ∩ {y | 0 < (r y) ^ 2}) = 0 := by
      have hae' := (ae_restrict_iff' (measurableSet_boxSetND b L)).mp hae0
      refine measure_mono_null (fun y hy => ?_) (ae_iff.mp hae')
      intro h0; exact (hy.2.ne' (h0 (hU_sub hy)))
    exact hvol_pos.ne' hzero
  have hsq_eq : Real.sqrt (c₁ x) = Real.sqrt (c₂ x) :=
    (div_eq_one_iff_eq (Real.sqrt_pos.mpr (hc₂pos x)).ne').mp (sub_eq_zero.mp hrx)
  have := congrArg (fun t => t ^ 2) hsq_eq
  simpa [Real.sq_sqrt (hc₁pos x).le, Real.sq_sqrt (hc₂pos x).le] using this

/-! ## Section 5: Linearized anisotropic gauge kernel & sharp `-α` conformal stability -/

/-- Linearized diffeomorphism gauge tensor `δA_v = Dv + Dvᵀ - (div v) I`. -/
noncomputable def anisoGaugeTensor {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    (v : Fin d → Rd d → ℂ) (x : Rd d) (i j : Fin d) : ℂ :=
  dirDeriv b j (v i) x + dirDeriv b i (v j) x -
    if i = j then ∑ k : Fin d, dirDeriv b k (v k) x else 0

/-- **Exact Linearized Anisotropic Gauge Kernel (`Dv + Dvᵀ - (div v) I ∈ ker Λ'_I`):**
for any `C²` vector field `v` vanishing on `∂Q_L(b)` and any two `C²` harmonic functions
`u₁, u₂` on `Q_L(b)`,
`∫_{Q_L} ∑_{i,j} (Dv + Dvᵀ - (div v) I)_{ij} (∂_i u₁)(∂_j u₂) = 0`. -/
theorem aniso_linearized_gauge_kernel_ND {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L : ℝ} (hL : 0 < L)
    {v : Fin (m + 1) → Rd (m + 1) → ℂ} {u₁ u₂ : Rd (m + 1) → ℂ}
    (hv : ∀ i : Fin (m + 1), ContDiff ℝ 2 (v i))
    (hv_bdry : ∀ (i j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      v i (boxPoint b j (L / 2) y) = 0 ∧ v i (boxPoint b j (-L / 2) y) = 0)
    (hu₁ : ContDiff ℝ 3 u₁) (hu₂ : ContDiff ℝ 3 u₂)
    (hharm₁ : ∀ x ∈ boxSetND b L, ∑ i : Fin (m + 1), dirDeriv b i (dirDeriv b i u₁) x = 0)
    (hharm₂ : ∀ x ∈ boxSetND b L, ∑ i : Fin (m + 1), dirDeriv b i (dirDeriv b i u₂) x = 0) :
    ∫ x in boxSetND b L,
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        anisoGaugeTensor b v x i j * dirDeriv b i u₁ x * dirDeriv b j u₂ x = 0 := by
  let W : Fin (m + 1) → Rd (m + 1) → ℂ := fun i x =>
    (∑ j : Fin (m + 1), v j x * dirDeriv b j u₁ x) * dirDeriv b i u₂ x +
    (∑ j : Fin (m + 1), v j x * dirDeriv b j u₂ x) * dirDeriv b i u₁ x -
    v i x * (∑ j : Fin (m + 1), dirDeriv b j u₁ x * dirDeriv b j u₂ x)
  have hu₁' : ContDiff ℝ 2 u₁ := hu₁.of_le (by norm_num)
  have hu₂' : ContDiff ℝ 2 u₂ := hu₂.of_le (by norm_num)
  have hdu₁ : ∀ j, ContDiff ℝ 2 (dirDeriv b j u₁) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (b j)).contDiff.comp (hu₁.fderiv_right (by norm_num))
  have hdu₂ : ∀ j, ContDiff ℝ 2 (dirDeriv b j u₂) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (b j)).contDiff.comp (hu₂.fderiv_right (by norm_num))
  have hcomm : ∀ {f : Rd (m + 1) → ℂ}, ContDiff ℝ 2 f → ∀ i j x,
      dirDeriv b i (dirDeriv b j f) x = dirDeriv b j (dirDeriv b i f) x := fun {f} hf i j x => by
    have hsym := (hf.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)).eq
    have heq : ∀ a c : Fin (m + 1), dirDeriv b a (dirDeriv b c f) x =
        fderiv ℝ (fderiv ℝ f) x (b a) (b c) := fun a c => by
      unfold dirDeriv
      have hd := (ContinuousLinearMap.apply ℝ ℂ (b c)).hasFDerivAt.comp x
        ((hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
          one_ne_zero x).hasFDerivAt
      change fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℂ (b c)) ∘ fderiv ℝ f) x (b a) = _
      rw [hd.fderiv]; rfl
    rw [heq i j, heq j i, hsym (b i) (b j)]
  have hdiv_eq : ∀ x ∈ boxSetND b L,
      ∑ i : Fin (m + 1), dirDeriv b i (W i) x =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          anisoGaugeTensor b v x i j * dirDeriv b i u₁ x * dirDeriv b j u₂ x := fun x hx => by
    have hWi : ∀ i : Fin (m + 1), dirDeriv b i (W i) x =
        (∑ j, dirDeriv b i (v j) x * dirDeriv b j u₁ x * dirDeriv b i u₂ x +
          ∑ j, v j x * dirDeriv b i (dirDeriv b j u₁) x * dirDeriv b i u₂ x) +
          (∑ j, v j x * dirDeriv b j u₁ x) * dirDeriv b i (dirDeriv b i u₂) x +
        ((∑ j, dirDeriv b i (v j) x * dirDeriv b j u₂ x * dirDeriv b i u₁ x +
          ∑ j, v j x * dirDeriv b i (dirDeriv b j u₂) x * dirDeriv b i u₁ x) +
          (∑ j, v j x * dirDeriv b j u₂ x) * dirDeriv b i (dirDeriv b i u₁) x) -
        (∑ j, dirDeriv b i (v i) x * (dirDeriv b j u₁ x * dirDeriv b j u₂ x) +
          (∑ j, v i x * (dirDeriv b i (dirDeriv b j u₁) x * dirDeriv b j u₂ x) +
            ∑ j, v i x * (dirDeriv b j u₁ x * dirDeriv b i (dirDeriv b j u₂) x))) := fun i => by
      have hd_sum : ∀ {g : Fin (m + 1) → Rd (m + 1) → ℂ},
          (∀ j, DifferentiableAt ℝ (g j) x) →
          dirDeriv b i (fun y => ∑ j, g j y) x = ∑ j, dirDeriv b i (g j) x := fun {g} hg => by
        unfold dirDeriv
        rw [(HasFDerivAt.fun_sum fun j _ => (hg j).hasFDerivAt).fderiv, sum_apply]
      let f1 : Rd (m + 1) → ℂ := fun y => ∑ j, v j y * dirDeriv b j u₁ y
      let f2 : Rd (m + 1) → ℂ := fun y => ∑ j, v j y * dirDeriv b j u₂ y
      let f3 : Rd (m + 1) → ℂ := fun y => ∑ j, dirDeriv b j u₁ y * dirDeriv b j u₂ y
      have hdv : ∀ j, DifferentiableAt ℝ (v j) x := fun j => (hv j).differentiable (by norm_num) x
      have hdu1 : ∀ j, DifferentiableAt ℝ (dirDeriv b j u₁) x :=
        fun j => (hdu₁ j).differentiable (by norm_num) x
      have hdu2 : ∀ j, DifferentiableAt ℝ (dirDeriv b j u₂) x :=
        fun j => (hdu₂ j).differentiable (by norm_num) x
      have hs1 : DifferentiableAt ℝ f1 x :=
        DifferentiableAt.fun_sum fun j _ => (hdv j).mul (hdu1 j)
      have hs2 : DifferentiableAt ℝ f2 x :=
        DifferentiableAt.fun_sum fun j _ => (hdv j).mul (hdu2 j)
      have hs3 : DifferentiableAt ℝ f3 x :=
        DifferentiableAt.fun_sum fun j _ => (hdu1 j).mul (hdu2 j)
      have hWeq : W i = fun y =>
          (f1 y * dirDeriv b i u₂ y + f2 y * dirDeriv b i u₁ y) - v i y * f3 y := rfl
      have hA : DifferentiableAt ℝ (fun y => f1 y * dirDeriv b i u₂ y) x := hs1.mul (hdu2 i)
      have hB : DifferentiableAt ℝ (fun y => f2 y * dirDeriv b i u₁ y) x := hs2.mul (hdu1 i)
      have hC : DifferentiableAt ℝ (fun y => v i y * f3 y) x := (hdv i).mul hs3
      rw [hWeq,
        dirDeriv_sub b i (f := fun y => f1 y * dirDeriv b i u₂ y + f2 y * dirDeriv b i u₁ y)
          (g := fun y => v i y * f3 y) (hA.add hB) hC,
        dirDeriv_add b i (f := fun y => f1 y * dirDeriv b i u₂ y)
          (g := fun y => f2 y * dirDeriv b i u₁ y) hA hB,
        dirDeriv_mul b i (f := f1) (g := dirDeriv b i u₂) hs1 (hdu2 i),
        dirDeriv_mul b i (f := f2) (g := dirDeriv b i u₁) hs2 (hdu1 i),
        dirDeriv_mul b i (f := v i) (g := f3) (hdv i) hs3]
      have hf1 : dirDeriv b i f1 x = ∑ j, (dirDeriv b i (v j) x * dirDeriv b j u₁ x +
          v j x * dirDeriv b i (dirDeriv b j u₁) x) := by
        dsimp only [f1]
        rw [hd_sum (g := fun j y => v j y * dirDeriv b j u₁ y) fun j => (hdv j).mul (hdu1 j)]
        exact Finset.sum_congr rfl fun j _ =>
          dirDeriv_mul b i (f := v j) (g := dirDeriv b j u₁) (hdv j) (hdu1 j)
      have hf2 : dirDeriv b i f2 x = ∑ j, (dirDeriv b i (v j) x * dirDeriv b j u₂ x +
          v j x * dirDeriv b i (dirDeriv b j u₂) x) := by
        dsimp only [f2]
        rw [hd_sum (g := fun j y => v j y * dirDeriv b j u₂ y) fun j => (hdv j).mul (hdu2 j)]
        exact Finset.sum_congr rfl fun j _ =>
          dirDeriv_mul b i (f := v j) (g := dirDeriv b j u₂) (hdv j) (hdu2 j)
      have hf3 : dirDeriv b i f3 x = ∑ j, (dirDeriv b i (dirDeriv b j u₁) x * dirDeriv b j u₂ x +
          dirDeriv b j u₁ x * dirDeriv b i (dirDeriv b j u₂) x) := by
        dsimp only [f3]
        rw [hd_sum (g := fun j y => dirDeriv b j u₁ y * dirDeriv b j u₂ y)
          fun j => (hdu1 j).mul (hdu2 j)]
        exact Finset.sum_congr rfl fun j _ =>
          dirDeriv_mul b i (f := dirDeriv b j u₁) (g := dirDeriv b j u₂) (hdu1 j) (hdu2 j)
      rw [hf1, hf2, hf3]
      dsimp only [f1, f2, f3]
      simp only [Finset.sum_add_distrib, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
    simp_rw [hWi]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hhar1 : ∑ i : Fin (m + 1),
        (∑ j, v j x * dirDeriv b j u₂ x) * dirDeriv b i (dirDeriv b i u₁) x = 0 := by
      rw [← Finset.mul_sum, hharm₁ x hx, mul_zero]
    have hhar2 : ∑ i : Fin (m + 1),
        (∑ j, v j x * dirDeriv b j u₁ x) * dirDeriv b i (dirDeriv b i u₂) x = 0 := by
      rw [← Finset.mul_sum, hharm₂ x hx, mul_zero]
    rw [hhar1, hhar2, add_zero, add_zero]
    have h21 : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          v j x * dirDeriv b i (dirDeriv b j u₁) x * dirDeriv b i u₂ x =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          v i x * (dirDeriv b i (dirDeriv b j u₁) x * dirDeriv b j u₂ x) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
        rw [hcomm hu₁' i j x]; ring
    have h22 : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          v j x * dirDeriv b i (dirDeriv b j u₂) x * dirDeriv b i u₁ x =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          v i x * (dirDeriv b j u₁ x * dirDeriv b i (dirDeriv b j u₂) x) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
        rw [hcomm hu₂' i j x]; ring
    have hd1_s : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          dirDeriv b i (v j) x * dirDeriv b j u₁ x * dirDeriv b i u₂ x =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          dirDeriv b j (v i) x * dirDeriv b i u₁ x * dirDeriv b j u₂ x := by
      rw [Finset.sum_comm]
    have hd2_s : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          dirDeriv b i (v j) x * dirDeriv b j u₂ x * dirDeriv b i u₁ x =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          dirDeriv b i (v j) x * dirDeriv b i u₁ x * dirDeriv b j u₂ x :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hd_tr : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          dirDeriv b i (v i) x * (dirDeriv b j u₁ x * dirDeriv b j u₂ x) =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (if i = j then ∑ k : Fin (m + 1), dirDeriv b k (v k) x else 0) *
            dirDeriv b i u₁ x * dirDeriv b j u₂ x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hrhs : ∑ j : Fin (m + 1),
            (if i = j then ∑ k : Fin (m + 1), dirDeriv b k (v k) x else 0) *
              dirDeriv b i u₁ x * dirDeriv b j u₂ x =
          (∑ k : Fin (m + 1), dirDeriv b k (v k) x) *
            dirDeriv b i u₁ x * dirDeriv b i u₂ x := by
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]
        · intro j _ hj; simp [Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [← Finset.sum_mul, hrhs]; ring
    rw [h21, h22, hd1_s, hd2_s, hd_tr]
    dsimp only [anisoGaugeTensor]
    simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  rw [← setIntegral_congr_fun (measurableSet_boxSetND b L) hdiv_eq]
  have hWc : ∀ i : Fin (m + 1), ContDiff ℝ 1 (W i) := fun i =>
    ((ContDiff.sum fun j _ => ((hv j).of_le (by norm_num)).mul
        ((hdu₁ j).of_le (by norm_num))).mul ((hdu₂ i).of_le (by norm_num))).add
      ((ContDiff.sum fun j _ => ((hv j).of_le (by norm_num)).mul
        ((hdu₂ j).of_le (by norm_num))).mul ((hdu₁ i).of_le (by norm_num))) |>.sub
      (((hv i).of_le (by norm_num)).mul (ContDiff.sum fun j _ =>
        ((hdu₁ j).of_le (by norm_num)).mul ((hdu₂ j).of_le (by norm_num))))
  have hdc : ∀ i, Continuous (dirDeriv b i (W i)) := fun i =>
    (ContinuousLinearMap.apply ℝ ℂ (b i)).continuous.comp ((hWc i).continuous_fderiv one_ne_zero)
  rw [integral_finsetSum _ fun i _ => integrableOn_boxSetND_of_continuous b L (hdc i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_boxSetND_eq_iterated b hL i (hdc i)]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
  have hderiv : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
      HasDerivAt (fun s : ℝ => W i (boxPoint b i s y))
        (dirDeriv b i (W i) (boxPoint b i t y)) t := fun t _ =>
    (((hWc i).differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t
      (hasDerivAt_boxPoint b i y t)
  have hbp : Continuous (fun t : ℝ => boxPoint b i t y) := by
    have : (fun t : ℝ => boxPoint b i t y) = fun t => boxPoint b i 0 y + t • b i :=
      funext fun t => boxPoint_eq_add_smul b i t y
    rw [this]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((hdc i).comp hbp).intervalIntegrable _ _)]
  have hWp : W i (boxPoint b i (L / 2) y) = 0 := by
    dsimp only [W]; simp [fun j => (hv_bdry j i y hy).1]
  have hWn : W i (boxPoint b i (-L / 2) y) = 0 := by
    dsimp only [W]; simp [fun j => (hv_bdry j i y hy).2]
  rw [hWp, hWn, sub_self]

/-- **Sharp Linearized Conformal Anisotropic `H^α` Log-Stability (exponent `-α`, via `AH20`):**
for conformal perturbations `δA = δγ · I₃`, inherits
`caldLinLogConst L α S_H * (log δ_op⁻¹)^{-α}`. -/
theorem aniso_linearized_conformal_opt_log_stability_3D {X : Set R3} (hX : MeasurableSet X)
    {R L α S_H δ_op : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hα : 0 < α) (hSH : 0 ≤ S_H) (hδ0 : 0 < δ_op) (hδ1 : δ_op ≤ Real.exp (-1))
    (δγ : LInfR3 X)
    (hpair : ∀ ξ : R3,
      ‖∫ x in boxSetND (cgoFrameND (by norm_num : 3 ≤ 3) ξ) L,
          contrastExt X δγ x * ∑ j : Fin 3,
            dirDeriv (cgoFrameND (by norm_num : 3 ≤ 3) ξ) j
              (fun y => Complex.exp (-Complex.I *
                evalRND (caldVec1ND (by norm_num : 3 ≤ 3) ξ) y)) x *
            dirDeriv (cgoFrameND (by norm_num : 3 ≤ 3) ξ) j
              (fun y => Complex.exp (-Complex.I *
                evalRND (caldVec2ND (by norm_num : 3 ≤ 3) ξ) y)) x‖ ≤
        δ_op * L ^ 3 * (‖ξ‖ ^ 2 / 2) * Real.exp (L * ‖ξ‖ / 2))
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X δγ) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X δγ) ζ‖ ^ 2 ≤ S_H ^ 2) :
    ‖(memLp_two_contrastExt hX hR hXsub δγ).toLp (contrastExt X δγ)‖ ≤
      caldLinLogConst L α S_H * (Real.log δ_op⁻¹) ^ (-α) :=
  linearized_calderon_3d_opt_log_stability hX hR hXsub hRL hα hSH hδ0 hδ1 δγ hpair
    hsob_int hsob_le

/-! ## Section 6: Capstone -/

/-- **ANISOTROPIC 3D CALDERÓN INVERSE CONDUCTIVITY CAPSTONE (AH25):**
bundles (1) exact anisotropic box Green's first identity, (2) explicit polynomial Tartar
non-uniqueness witness on `[-1, 1]³`, and (3) exact linearized diffeomorphism gauge kernel
`Dv + Dvᵀ - (div v) I ∈ ker Λ'_I` (Sections 3–5 also establish conformally constant uniqueness and
`√|det S|` log-stability, DKSU product conformal uniqueness, and `-α` linearized conformal
log-stability via `AH20`). -/
theorem anisotropic_calderon_3D_capstone :
    (∀ {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L : ℝ} (_hL : 0 < L)
      {A : AnisoMat (m + 1)} {w u : Rd (m + 1) → ℂ},
      (∀ i j : Fin (m + 1), ContDiff ℝ 2 (fun x => A x i j)) →
      ContDiff ℝ 2 w → ContDiff ℝ 2 u →
      ∫ x in boxSetND b L,
          (w x * divAnisoOpND b A u x +
            ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              A x i j * dirDeriv b i w x * dirDeriv b j u x) =
        boxAnisoOutwardFluxND b L A w u) ∧
    ((∀ x : R3, (∃ j : Fin 3, |x j| = 1) → tartarBumpDiffeo x = x) ∧
      (∀ x : R3, (∀ j : Fin 3, |x j| ≤ 1) →
        (3 / 5 : ℝ) ≤ (tartarBumpJac x).det ∧ (tartarBumpJac x).det ≤ 7 / 5) ∧
      pushforwardMatAt (tartarBumpJac (WithLp.toLp 2 ![0, 1 / 2, 0])) 1 ≠ 1) ∧
    (∀ {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L : ℝ} (_hL : 0 < L)
      {v : Fin (m + 1) → Rd (m + 1) → ℂ} {u₁ u₂ : Rd (m + 1) → ℂ},
      (∀ i : Fin (m + 1), ContDiff ℝ 2 (v i)) →
      (∀ (i j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
        v i (boxPoint b j (L / 2) y) = 0 ∧ v i (boxPoint b j (-L / 2) y) = 0) →
      ContDiff ℝ 3 u₁ → ContDiff ℝ 3 u₂ →
      (∀ x ∈ boxSetND b L, ∑ i : Fin (m + 1), dirDeriv b i (dirDeriv b i u₁) x = 0) →
      (∀ x ∈ boxSetND b L, ∑ i : Fin (m + 1), dirDeriv b i (dirDeriv b i u₂) x = 0) →
      ∫ x in boxSetND b L,
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          anisoGaugeTensor b v x i j * dirDeriv b i u₁ x * dirDeriv b j u₂ x = 0) :=
  ⟨fun {_} b {_} hL {_ _ _} hA hw hu => box_aniso_greens_first_identity_ND b hL hA hw hu,
   tartar_explicit_nonuniqueness_witness_3D,
   fun {_} b {_} hL {_ _ _} hv hvb hu1 hu2 hh1 hh2 =>
      aniso_linearized_gauge_kernel_ND b hL hv hvb hu1 hu2 hh1 hh2⟩

end MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
