/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Homogeneous
public import TauCeti.Geometry.Symplectic.Liouville.Skeleton

/-!
# Boundary profiles of homogeneous functions

On a Liouville completion, the radial coordinate along a trajectory starting on the boundary
is exponential in time. Hence all such trajectories leave any fixed compact set uniformly.
If `F` is homogeneous of degree `d` at infinity and differentiable outside a compact set,
its continuous boundary profile `f` satisfies `F (flowOf Z t y) = Real.exp (d * t) * f y`
for every boundary point `y` once `t` is sufficiently large.
-/

public section

open Set Filter
open scoped Manifold Topology ContDiff

namespace TauCeti.IsLiouvilleCompletion

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}
  {Z : (x : M) → TangentSpace I x}

/-- Suppose `F` is homogeneous of degree `d` at infinity and differentiable outside a compact set.
There is a unique continuous boundary profile `f` such that for all sufficiently large `t`
and all boundary points `y` simultaneously, `F (flowOf Z t y) = Real.exp (d * t) * f y`. -/
theorem existsUnique_continuousMap_apply_flowOf_eq_exp_mul (h : IsLiouvilleCompletion σ α W)
    (hZ : RoughForm.interior Z σ.val = α.val) {F : M → ℝ} {d : ℝ}
    (hd : IsHomogeneousAtInfinity Z d F) (hF : ∀ᶠ x in cocompact M, MDifferentiableAt I 𝓘(ℝ) F x) :
    ∃! f : C(↥(frontier W), ℝ), ∀ᶠ t in atTop, ∀ y : ↥(frontier W),
      F (flowOf Z t y) = Real.exp (d * t) * f y := by
  obtain ⟨K, hK, hscale⟩ := hd.exists_isCompact_apply_flowOf_eq (h.isCompleteVectorField hZ)
    ((h.contMDiff_of_interior_eq hZ).of_le (by simp)) hF
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (h.eventually_forall_notMem_interior_flowOf hZ
      ((eventually_mem_set.mpr hK.compl_mem_cocompact).and hF))
  have hc : Continuous (fun y : ↥(frontier W) ↦ F (flowOf Z T y)) := by
    refine continuous_iff_continuousAt.2 fun y ↦ ?_
    have := h.finiteDimensional y
    have hψ : Continuous (flowOf Z T) := by
      rw [h.flowOf_eq_globalFlowDiffeomorph hZ]
      exact Diffeomorph.continuous _
    exact ((hT T le_rfl y y.property.2).2.continuousAt.comp hψ.continuousAt).comp
      continuous_subtypeVal.continuousAt
  let f : C(↥(frontier W), ℝ) :=
    ⟨fun y ↦ Real.exp (-(d * T)) * F (flowOf Z T y), continuous_const.mul hc⟩
  have hf : ∀ᶠ t in atTop, ∀ y : ↥(frontier W), F (flowOf Z t y) = Real.exp (d * t) * f y := by
    filter_upwards [eventually_ge_atTop T] with t ht
    intro y
    have hs := hscale (flowOf Z T y) (t - T) fun s hs ↦ by
      rw [uIcc_of_le (sub_nonneg.mpr ht)] at hs
      rw [h.flowOf_flowOf hZ]
      exact (hT _ (le_add_of_nonneg_left hs.1) y y.property.2).1
    rw [h.flowOf_flowOf hZ, sub_add_cancel, mul_sub, sub_eq_add_neg, Real.exp_add, mul_assoc] at hs
    exact hs
  refine ⟨f, hf, fun g hg ↦ ?_⟩
  obtain ⟨t, ht, ht'⟩ := (hf.and hg).exists
  ext y
  exact mul_left_cancel₀ (Real.exp_ne_zero _) ((ht' y).symm.trans (ht y))

end TauCeti.IsLiouvilleCompletion
