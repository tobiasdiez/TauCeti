/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Rank
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.LocallyConvex.HahnBanach
import TauCeti.Geometry.Manifold.ConstantRank.Basic

/-!
# Images of maps of bounded rank

Let `f : M → N` be a `C^n` map, `1 ≤ n`, between boundaryless manifolds over `ℝ` or `ℂ`, with a
finite-dimensional source, whose rank on an open set `U` is at most the dimension of a normed
space `G`. Let `g : G → M` be `C^n` at `y`, with `g y ∈ U`, such that the derivative of `f ∘ g` at
`y` is injective (so `G` is finite-dimensional). Then near `g y`, `f` takes only values that `f ∘ g`
takes near `y`: for every neighbourhood `W` of `y`, all points near `g y` are sent by `f` into
`f (g W)` (`ContMDiffOn.eventually_apply_mem_image_comp`). So near `g y` the image of `f` is that
of the slice `f ∘ g`.

The rank of `f` at `g y` is then exactly `dim G`, its maximum on `U`, so by the constant rank
theorem `ContMDiffOn.exists_openPartialHomeomorph_comp_eq_mfderiv_comp` the map `f` reads as its
derivative `T` at `g y` in suitable coordinates. In these coordinates `f ∘ g` takes values in the
`dim G`-dimensional image of `T`, with an invertible derivative at `y`, so by the inverse function
theorem it maps `W` onto a neighbourhood of `T (φ (g y))` in that image
(`HasStrictFDerivAt.eventually_apply_mem_image_comp`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer GTM 218 (2013),
  Theorem 4.12 (the rank theorem).
-/

public section

open Function Set Filter Module
open scoped Manifold Topology ContDiff

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **A map of injective derivative into the image of a linear map is locally onto it.** Let
`σ : G → E` have strict derivative `σ'` at `y`, and let `T : E →L[𝕜] F` have rank at most `dim G`
with `T ∘ σ'` injective. Then `T ∘ σ` maps every neighbourhood `W` of `y` onto a neighbourhood of
`T (σ y)` in the image of `T`: for all `v` near `σ y`, `T v` is a value of `T ∘ σ` on `W`. -/
theorem HasStrictFDerivAt.eventually_apply_mem_image_comp {σ : G → E} {σ' : G →L[𝕜] E} {y : G}
    (hσ : HasStrictFDerivAt σ σ' y) {T : E →L[𝕜] F}
    (hT : finrank 𝕜 (LinearMap.range (T : E →ₗ[𝕜] F)) ≤ finrank 𝕜 G)
    (hinj : Injective (T.comp σ')) {W : Set G} (hW : W ∈ 𝓝 y) :
    ∀ᶠ v in 𝓝 (σ y), T v ∈ (T ∘ σ) '' W := by
  -- `G` injects into the image of `T`, so it is finite-dimensional.
  have : FiniteDimensional 𝕜 G :=
    have := Submodule.finiteDimensional_of_le
      (LinearMap.range_comp_le_range (σ' : G →ₗ[𝕜] E) (T : E →ₗ[𝕜] F))
    (LinearEquiv.ofInjective ((T : E →ₗ[𝕜] F).comp (σ' : G →ₗ[𝕜] E)) hinj).symm.finiteDimensional
  have : CompleteSpace G := FiniteDimensional.completeSpace 𝕜 G
  have : CompleteSpace (LinearMap.range (T : E →ₗ[𝕜] F)) := FiniteDimensional.completeSpace 𝕜 _
  have hGT : finrank 𝕜 G ≤ finrank 𝕜 (LinearMap.range (T : E →ₗ[𝕜] F)) := by
    rw [← LinearMap.finrank_range_of_inj hinj]
    exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  -- Project `F` onto the image of `T`, so that `T ∘ σ` has a surjective strict derivative.
  obtain ⟨P, hP⟩ :=
    Submodule.ClosedComplemented.of_finiteDimensional (LinearMap.range (T : E →ₗ[𝕜] F))
  have hPT (v : E) : (P (T v) : F) = T v := congrArg Subtype.val (hP ⟨T v, v, rfl⟩)
  have hsurj : LinearMap.range ((P.comp T).comp σ' :
      G →ₗ[𝕜] LinearMap.range (T : E →ₗ[𝕜] F)) = ⊤ := by
    refine LinearMap.range_eq_top.2 ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm hGT hT)).1 fun z₁ z₂ hz ↦ hinj ?_)
    have h : (P (T (σ' z₁)) : F) = P (T (σ' z₂)) := congrArg Subtype.val hz
    rwa [hPT, hPT] at h
  have hW' : (fun z ↦ P.comp T (σ z)) '' W ∈ 𝓝 (P.comp T (σ y)) := by
    have h := image_mem_map (m := fun z ↦ P.comp T (σ z)) hW
    rwa [((P.comp T).hasStrictFDerivAt.comp y hσ).map_nhds_eq_of_surj hsurj] at h
  filter_upwards [(P.comp T).continuous.tendsto (σ y) hW'] with v ⟨z, hzW, hz⟩
  refine ⟨z, hzW, ?_⟩
  have h : (P (T (σ z)) : F) = P (T v) := congrArg Subtype.val hz
  rwa [hPT, hPT] at h

variable [CompleteSpace F] {H H' M N : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] {J : ModelWithCorners 𝕜 F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]

omit [FiniteDimensional 𝕜 E] [CompleteSpace F] [I.Boundaryless]
  [J.Boundaryless] [IsManifold I n M] [IsManifold J n N] in
/-- A partial homeomorphism from `N` to a normed space whose inverse is differentiable at the image
of `z` has an injective derivative at `z`. -/
private theorem injective_mfderiv_of_mdifferentiableAt_symm {ψ : OpenPartialHomeomorph N F}
    {z : N} (hz : z ∈ ψ.source) (hψ : MDifferentiableAt J 𝓘(𝕜, F) ψ z)
    (hψi : MDifferentiableAt 𝓘(𝕜, F) J ψ.symm (ψ z)) : Injective (mfderiv J 𝓘(𝕜, F) ψ z) := by
  refine LeftInverse.injective (g := mfderiv 𝓘(𝕜, F) J ψ.symm (ψ z)) fun v ↦ ?_
  have h := mfderiv_comp z hψi hψ
  have hev : ψ.symm ∘ ψ =ᶠ[𝓝 z] id := ψ.eventually_left_inverse hz
  rw [hev.mfderiv_eq, mfderiv_id] at h
  exact (congrArg (· v) h).symm

/-- **The image of a map of bounded rank near a slice.** Let `f : M → N` be `C^n`, `1 ≤ n`, on an
open set `U`, with rank at most `dim G` on `U`, and let `g : G → M` be `C^n` at `y`, with
`g y ∈ U`, such that `f ∘ g` has an injective derivative at `y`. Then for every neighbourhood `W`
of `y`, every point near `g y` is sent by `f` into `f (g W)`. -/
theorem ContMDiffOn.eventually_apply_mem_image_comp {f : M → N} {U : Set M}
    (hf : ContMDiffOn I J n f U) (hU : IsOpen U) (hn : 1 ≤ n) {g : G → M} {y : G}
    (hg : ContMDiffAt 𝓘(𝕜, G) I n g y) (hgy : g y ∈ U)
    (hrank : ∀ x ∈ U, TauCeti.mfderivRank I J f x ≤ finrank 𝕜 G)
    (hinj : Injective (mfderiv 𝓘(𝕜, G) J (f ∘ g) y)) {W : Set G} (hW : W ∈ 𝓝 y) :
    ∀ᶠ x in 𝓝 (g y), f x ∈ (f ∘ g) '' W := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hfd : MDifferentiableAt I J f (g y) :=
    (hf.contMDiffAt (hU.mem_nhds hgy)).mdifferentiableAt hn0
  have hgd := hg.mdifferentiableAt hn0
  -- The rank of `f` at `g y` is at least `dim G`, hence the maximum of the rank on `U`.
  have hle : finrank 𝕜 G ≤ TauCeti.mfderivRank I J f (g y) := by
    -- The tangent space of `G` at `y` is `G` itself.
    have hdim : finrank 𝕜 (LinearMap.range (mfderiv 𝓘(𝕜, G) J (f ∘ g) y).toLinearMap) =
        finrank 𝕜 G := LinearMap.finrank_range_of_inj hinj
    rw [TauCeti.mfderivRank_def, ← hdim, mfderiv_comp y hfd hgd]
    exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  obtain ⟨φ, ψ, hxφ, -, -, hφ, -, -, hψ, hψi, hmaps, hlin⟩ :=
    hf.exists_openPartialHomeomorph_comp_eq_mfderiv_comp hU hgy hn
      fun x hx ↦ (hrank x hx).trans hle
  -- In the coordinates `φ` and `ψ`, `f` is the continuous linear map `T`.
  let T : E →L[𝕜] F := (tangentSpaceCastModel J (f (g y))).toContinuousLinearMap.comp
    ((mfderiv I J f (g y)).comp (tangentSpaceCastModel I (g y)).symm.toContinuousLinearMap)
  have hT (x : M) (hx : x ∈ φ.source) : ψ (f x) = T (φ x) := hlin x hx
  have hTrank : finrank 𝕜 (LinearMap.range (T : E →ₗ[𝕜] F)) ≤ finrank 𝕜 G := by
    refine le_trans ?_ (hrank _ hgy)
    rw [TauCeti.mfderivRank_def,
      show LinearMap.range (T : E →ₗ[𝕜] F) = _ from LinearMap.range_comp _ _]
    exact (Submodule.finrank_map_le _ _).trans
      (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))
  -- In these coordinates, `f ∘ g` is `T ∘ σ` with `σ = φ ∘ g`, which is `C^n` at `y`.
  have hgφ : ∀ᶠ z in 𝓝 y, g z ∈ φ.source := hg.continuousAt (φ.open_source.mem_nhds hxφ)
  have hσ : ContDiffAt 𝕜 n (φ ∘ g) y := contMDiffAt_iff_contDiffAt.1
    ((hφ.contMDiffAt (φ.open_source.mem_nhds hxφ)).comp y hg)
  have hσd : HasFDerivAt (φ ∘ g) (fderiv 𝕜 (φ ∘ g) y) y :=
    (hσ.differentiableAt hn0).hasFDerivAt
  -- `T ∘ σ'` is the derivative of `ψ ∘ (f ∘ g)` at `y`, which is injective.
  have hDinj : Injective (T.comp (fderiv 𝕜 (φ ∘ g) y)) := by
    have hψd := (hψ.contMDiffAt (ψ.open_source.mem_nhds (hmaps hxφ))).mdifferentiableAt hn0
    have h : Injective (mfderiv 𝓘(𝕜, G) 𝓘(𝕜, F) (ψ ∘ (f ∘ g)) y) := by
      rw [mfderiv_comp y hψd (hfd.comp y hgd)]
      exact (injective_mfderiv_of_mdifferentiableAt_symm (hmaps hxφ) hψd
        ((hψi.contMDiffAt (ψ.open_target.mem_nhds (ψ.map_source (hmaps hxφ)))).mdifferentiableAt
          hn0)).comp hinj
    have hEq : ψ ∘ (f ∘ g) =ᶠ[𝓝 y] T ∘ (φ ∘ g) := hgφ.mono fun z hz ↦ hT (g z) hz
    rw [hEq.mfderiv_eq, (T.hasFDerivAt.comp y hσd).hasMFDerivAt.mfderiv] at h
    -- The cast between the tangent spaces of `F` at two points is the identity of `F`.
    exact fun z₁ z₂ hz ↦ h (congrArg (tangentSpaceCast 𝓘(𝕜, F) ((T ∘ (φ ∘ g)) y)
      ((ψ ∘ (f ∘ g)) y)) hz)
  have himage := (hσ.hasStrictFDerivAt hσd hn0).eventually_apply_mem_image_comp hTrank hDinj
    (inter_mem hW hgφ)
  filter_upwards [φ.open_source.mem_nhds hxφ, (φ.continuousAt hxφ).eventually himage]
    with x hx ⟨z, ⟨hzW, hzφ⟩, hz⟩
  exact ⟨z, hzW, ψ.injOn (hmaps hzφ) (hmaps hx) (by rw [hT _ hzφ, hT _ hx]; exact hz)⟩
