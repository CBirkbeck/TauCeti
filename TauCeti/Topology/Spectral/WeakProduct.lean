/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Spectral.Visibility
public import TauCeti.Topology.Spectral.SpectralMap

/-!
# Weak visibility in binary products

Weak visibility is coordinatewise even when the prespectral factors are not compact.
To cover the strict generalizations of a pair, thicken each coordinate witness by a compact
open neighbourhood of the other coordinate. This avoids assuming the projections are spectral.
-/

public section

open Set Topology TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Compact open rectangles form a basis for the product of two prespectral spaces. -/
instance PrespectralSpace.prod [PrespectralSpace X] [PrespectralSpace Y] :
    PrespectralSpace (X × Y) := by
  refine .of_isTopologicalBasis (PrespectralSpace.isTopologicalBasis.prod
    PrespectralSpace.isTopologicalBasis) ?_
  rintro _ ⟨U, ⟨_, hU⟩, V, ⟨_, hV⟩, rfl⟩
  exact hU.prod hV

namespace TauCeti

/-- Weak visibility pulls back along a spectral map at a point with singleton fibre. -/
theorem isLocallyClosed_singleton_inverseTopology_of_fiber {f : X → Y} (hf : IsSpectralMap f)
    (x : X) (hx : ∀ z, f z = f x → z = x)
    (h : @IsLocallyClosed Y (inverseTopology Y) {f x}) :
    @IsLocallyClosed X (inverseTopology X) {x} := by
  have hcont : @Continuous X Y (inverseTopology X) (inverseTopology Y) f := by
    rw [inverseTopology_def Y]
    exact (continuous_generateFrom_iff (t := inverseTopology X)).mpr fun _ ⟨hs, hc⟩ ↦
      isOpen_inverseTopology_of_isClosed (hs.preimage hf.continuous)
        (hf.isCompact_preimage_of_isOpen hs.isOpen_compl hc)
  have he : f ⁻¹' {f x} = {x} := Set.ext fun z ↦ ⟨hx z, fun e ↦ congrArg f e⟩
  rw [← he]
  exact @IsLocallyClosed.preimage X Y (inverseTopology X) (inverseTopology Y) _ h f hcont

variable [PrespectralSpace X] [PrespectralSpace Y]

/-- A pair is weakly visible exactly when both coordinates are weakly visible. -/
theorem isLocallyClosed_singleton_inverseTopology_prod_iff (x : X) (y : Y) :
    @IsLocallyClosed (X × Y) (inverseTopology (X × Y)) {(x, y)} ↔
      @IsLocallyClosed X (inverseTopology X) {x} ∧ @IsLocallyClosed Y (inverseTopology Y) {y} := by
  constructor
  · intro h
    exact ⟨isLocallyClosed_singleton_inverseTopology_of_fiber (isSpectralMap_prodMk_left y)
      x (fun _ e ↦ congrArg Prod.fst e) h,
      isLocallyClosed_singleton_inverseTopology_of_fiber (isSpectralMap_prodMk_right x)
        y (fun _ e ↦ congrArg Prod.snd e) h⟩
  simp only [isLocallyClosed_singleton_inverseTopology_iff]
  rintro ⟨⟨U, ho, hc, hn, hu⟩, V, po, pc, pn, hv⟩
  obtain ⟨A, ⟨ao, ac⟩, ha, _⟩ := PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open
    (mem_univ x) isOpen_univ
  obtain ⟨B, ⟨bo, bc⟩, hb, _⟩ := PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open
    (mem_univ y) isOpen_univ
  refine ⟨U ×ˢ B ∪ A ×ˢ V, (ho.prod bo).union (ao.prod po), (hc.prod bc).union (ac.prod pc),
    fun h ↦ h.elim (fun e ↦ hn e.1) (fun e ↦ pn e.2), ?_⟩
  rintro ⟨a, b⟩ h hne
  have h₁ : a ⤳ x := h.map continuous_fst
  have h₂ : b ⤳ y := h.map continuous_snd
  by_cases e : a = x
  · exact Or.inr ⟨h₁.mem_open ao ha, hv b h₂ fun d ↦ hne (Prod.ext e d)⟩
  exact Or.inl ⟨hu a h₁ e, h₂.mem_open bo hb⟩

end TauCeti
