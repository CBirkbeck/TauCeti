/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Spectral.Visibility
public import TauCeti.Topology.Spectral.PatchCriterion
import TauCeti.Topology.InductiveDimension.Pi
import TauCeti.Topology.Perfect

/-!
# Visibility in compact Hausdorff products

Visibility means that the closure of the point is Thomason. In compact Hausdorff spaces
this singles out the isolated points. In a product, isolating a point by a basic open
can constrain only finitely many coordinates.

Boolean cubes therefore separate the two notions of visibility in tensor-triangular
geometry. Every point is weakly visible by the T₁ criterion of Barthel, Heard and Sanders,
*Stratification in tensor triangular geometry*, Remark 2.4, but in an infinite cube
no point is visible.
-/

public section

open Set Topology TopologicalSpace

namespace TauCeti

variable {ι : Type*}

/-- In a product of compact Hausdorff spaces, a point is visible precisely when each
coordinate is isolated and only finitely many factors have more than one point. -/
theorem isOpen_closure_singleton_inverseTopology_pi_iff {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    (x : ∀ i, X i) :
    IsOpen[inverseTopology (∀ i, X i)] (closure {x}) ↔
      (∀ i, IsOpen ({x i} : Set (X i))) ∧ {i | Nontrivial (X i)}.Finite := by
  classical
  rw [isOpen_closure_singleton_inverseTopology_iff, closure_singleton]
  constructor
  · intro hc
    have h := isClosed_compl_iff.mp hc.isClosed
    constructor
    · intro i
      have he : Function.update x i ⁻¹' {x} = {x i} := by
        ext y
        simp only [mem_preimage, mem_singleton_iff]
        exact ⟨fun e ↦ by simpa using congrFun e i, by rintro rfl; simp⟩
      rw [← he]
      exact h.preimage (continuous_const.update i continuous_id)
    · by_contra hi
      have : PerfectSpace (∀ i, X i) := perfectSpace_pi_iff.mpr (.inl hi)
      exact (PerfectSpace.not_isolated x).ne ((isOpen_singleton_iff_punctured_nhds x).mp h)
  · rintro ⟨ho, hf⟩
    exact (isOpen_singleton_pi x ho hf).isClosed_compl.isCompact

/-- Boolean cubes are spectral and every point is weakly visible, whereas visibility
of any given point detects finiteness of the index type. -/
theorem boolCube_visibility (x : ι → Bool) :
    SpectralSpace (ι → Bool) ∧ @IsLocallyClosed _ (inverseTopology (ι → Bool)) {x} ∧
      (IsOpen[inverseTopology (ι → Bool)] (closure {x}) ↔ Finite ι) := by
  have h := spectralSpace_of_zeroDimensionalSpace (ι → Bool)
  refine ⟨h, isLocallyClosed_singleton_inverseTopology_of_t1 x, ?_⟩
  rw [isOpen_closure_singleton_inverseTopology_pi_iff]
  have he : {_i : ι | Nontrivial Bool} = univ :=
    eq_univ_of_forall fun _ ↦ (inferInstance : Nontrivial Bool)
  simp [isOpen_discrete, he, Set.finite_univ_iff]

end TauCeti
