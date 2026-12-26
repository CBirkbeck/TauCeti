/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.Shift.Basic
public import TauCeti.Geometry.Symplectic.Lagrangian.Inertia.Microstalk

/-!
# Changing the test function for a microstalk

Let `X` and `Y` be the local cohomology stalks for test graphs `T` and `T'`. The test-change
formula of Guillermou, *Sheaves and symplectic geometry of cotangent bundles*, Proposition
1.4.1, compares `Y` with a shift of `X` by half the difference of inertia indices.

We isolate the categorical normalization in any category with integer shifts. Given the
numerical identity supplied by `microstalkShift_sub_microstalkShift` for transverse tests,
the comparisons correspond bijectively to isomorphisms of the normalized objects. This
does not assume a preferred comparison or construct one from sheaf theory.
-/

public section

open CategoryTheory

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {σ : SymplecticForm V}
  {F L T T' : Submodule ℝ V} {h : IsCompl F T} {h' : IsCompl F T'}
  {C : Type*} [Category* C] [HasShift C ℤ]

/-- Normalize a change of test function, reversibly. Shift the comparison by the correction
for the second test, then combine the shifts on the first stalk. -/
noncomputable def microstalkTestChangeEquiv
    (hs : (σ.microstalkShift L h : ℤ) - σ.microstalkShift L h' =
      (σ.inertiaIndex F L T - σ.inertiaIndex F L T') / 2) (X Y : C) :
    (Y ≅ X⟦(σ.inertiaIndex F L T - σ.inertiaIndex F L T') / 2⟧) ≃
      (Y⟦(σ.microstalkShift L h' : ℤ)⟧ ≅ X⟦(σ.microstalkShift L h : ℤ)⟧) :=
  (shiftEquiv C (σ.microstalkShift L h' : ℤ)).fullyFaithfulFunctor.isoEquiv.trans
    (Iso.isoCongrRight ((shiftFunctorAdd' C _ _ _ (sub_eq_iff_eq_add.mp hs).symm).app X).symm)

/-- The normalized comparisons form a commuting square exactly when the original ones do. -/
theorem microstalkTestChangeEquiv_naturality_iff
    (hs : (σ.microstalkShift L h : ℤ) - σ.microstalkShift L h' =
      (σ.inertiaIndex F L T - σ.inertiaIndex F L T') / 2)
    {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y')
    (e : Y ≅ X⟦(σ.inertiaIndex F L T - σ.inertiaIndex F L T') / 2⟧)
    (e' : Y' ≅ X'⟦(σ.inertiaIndex F L T - σ.inertiaIndex F L T') / 2⟧) :
    g⟦(σ.microstalkShift L h' : ℤ)⟧' ≫ (microstalkTestChangeEquiv hs X' Y' e').hom =
      (microstalkTestChangeEquiv hs X Y e).hom ≫ f⟦(σ.microstalkShift L h : ℤ)⟧' ↔
    g ≫ e'.hom = e.hom ≫ f⟦(σ.inertiaIndex F L T - σ.inertiaIndex F L T') / 2⟧' := by
  let S := shiftFunctor C (σ.microstalkShift L h' : ℤ)
  let a := shiftFunctorAdd' C _ _ _ (sub_eq_iff_eq_add.mp hs).symm
  change S.map g ≫ 𝟙 _ ≫ S.map e'.hom ≫ a.inv.app X' =
    (𝟙 _ ≫ S.map e.hom ≫ a.inv.app X) ≫ _ ↔ _
  rw [Category.id_comp, Category.id_comp, Category.assoc, ← a.inv.naturality f,
    ← Category.assoc, ← Category.assoc, cancel_mono, ← S.map_comp]
  change S.map _ = S.map _ ≫ S.map _ ↔ _
  rw [← S.map_comp]
  exact ⟨fun w => S.map_injective w, congrArg S.map⟩

end TauCeti.SymplecticForm
