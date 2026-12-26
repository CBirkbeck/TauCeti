/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Inertia.Leray
public import TauCeti.LinearAlgebra.Submodule.Compl
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# The microstalk shift as a positive index

For a vertical Lagrangian `F`, a tangent Lagrangian `L` and a test graph `T` transverse to
both, the microstalk shift is half the sum of the inertia index and the codimension of
`F ⊓ L` in `L`. We compute it without division as the positive index of the Leray graph
form on `L`. This normalization subtracts half the dimension of `F ⊓ L` from the
pure-sheaf shift in Guillermou (1.4.4), giving an integral shift. The change of shift
is motivated by the relative degree in Guillermou's Proposition 1.4.1. We prove only
the linear index identity here, leaving the sheaf isomorphism outside this calculation.

## References

* S. Guillermou, *Sheaves and symplectic geometry of cotangent bundles*, arXiv:1905.07341,
  Section 1.4.
-/

public section

open Module QuadraticMap LinearMap.BilinForm

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {σ : SymplecticForm V}
  {F L T T' : Submodule ℝ V}

variable (σ) in
/-- The positive index of the Leray graph form on `L`. In finite dimension, for Lagrangian
`L`, isotropic `F` and `T`, and `Disjoint L T`, this is the microstalk shift
`(inertiaIndex F L T + dim L - dim (F ⊓ L)) / 2`. For nontransverse tests the index is
smaller by half the dimension of `L ⊓ T`. -/
noncomputable def microstalkShift (L : Submodule ℝ V) (h : IsCompl F T) : ℕ :=
  sigPos (σ.toBilinForm.lerayGraphForm h L)

variable (σ) in
/-- Express the shift in terms of the positive index without dimension assumptions. -/
theorem microstalkShift_def (L : Submodule ℝ V) (h : IsCompl F T) :
    σ.microstalkShift L h = sigPos (σ.toBilinForm.lerayGraphForm h L) := (rfl)

/-- Purely vertical tangent directions contribute zero to the microstalk shift,
as in the normal factor of a split conormal. -/
theorem microstalkShift_eq_zero_of_le (σ : SymplecticForm V) (h : IsCompl F T)
    (hL : L ≤ F) : σ.microstalkShift L h = 0 := by
  have hz : σ.toBilinForm.lerayGraphForm h L = 0 := by
    ext y
    have he : (lerayGraphMap h L y : V) = -(y : V) :=
      lerayGraphMap_eq_of_mem (F.neg_mem (hL y.property)) (by simp)
    rw [lerayGraphForm_apply, he, map_neg, σ.isAlt y, neg_zero, mul_zero]
    rfl
  rw [microstalkShift_def, hz, QuadraticForm.sigPos_zero]

/-- Microstalk shifts add under products of test splittings. Only the tangent
subspaces need to be finite dimensional. The test may meet the tangent space. -/
theorem microstalkShift_prod {W : Type*} [AddCommGroup W] [Module ℝ W]
    (σ : SymplecticForm V) (ω : SymplecticForm W) {G U : Submodule ℝ W}
    (L : Submodule ℝ V) (M : Submodule ℝ W) [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    (h : IsCompl F T) (k : IsCompl G U) :
    (σ.prod ω).microstalkShift (L.prod M) (h.prod k) =
      σ.microstalkShift L h + ω.microstalkShift M k := by
  have he : ((σ.prod ω).toBilinForm.lerayGraphForm (h.prod k) (L.prod M)).Equivalent
      ((σ.toBilinForm.lerayGraphForm h L).prod (ω.toBilinForm.lerayGraphForm k M)) := by
    refine ⟨⟨L.prodEquiv M, fun x ↦ ?_⟩⟩
    let y := L.prodEquiv M x
    have hg : (lerayGraphMap (h.prod k) (L.prod M) x : V × W) =
        ((lerayGraphMap h L y.1 : V), (lerayGraphMap k M y.2 : W)) :=
      lerayGraphMap_eq_of_mem ⟨Submodule.coe_mem _, Submodule.coe_mem _⟩
        ⟨add_lerayGraphMap_mem h L y.1, add_lerayGraphMap_mem k M y.2⟩
    rw [QuadraticMap.prod_apply, lerayGraphForm_apply, lerayGraphForm_apply,
      lerayGraphForm_apply, hg]
    exact (mul_add _ _ _).symm
  rw [microstalkShift_def, he.sigPos_eq, QuadraticForm.sigPos_prod]
  rfl

variable [FiniteDimensional ℝ V]

/-- The doubled shift with both intersection corrections, allowing the test graph to
meet the tangent space nontrivially. -/
theorem two_mul_microstalkShift (hF : σ.IsIsotropic F) (hL : σ.IsLagrangian L)
    (hT : σ.IsIsotropic T) (h : IsCompl F T) :
    2 * (σ.microstalkShift L h : ℤ) = σ.inertiaIndex F L T + finrank ℝ L -
      finrank ℝ ↥(F ⊓ L) - finrank ℝ ↥(L ⊓ T) := by
  have hs := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := σ.toBilinForm.lerayGraphForm h L)
  rw [← Submodule.finrank_map_subtype_eq L (σ.toBilinForm.lerayGraphForm h L).radical,
    map_radical_lerayGraphForm σ.isAlt (isIsotropic_iff_le.mp hF)
      (le_antisymm (isCoisotropic_iff_le.mp hL.isCoisotropic)
        (isIsotropic_iff_le.mp hL.isIsotropic)) (isIsotropic_iff_le.mp hT)] at hs
  have hd : Disjoint (F ⊓ L) (L ⊓ T) := h.disjoint.mono inf_le_left inf_le_right
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (F ⊓ L) (L ⊓ T)
  rw [hd.eq_bot, finrank_bot] at hr
  rw [microstalkShift_def, σ.inertiaIndex_eq_signature_lerayGraphForm (L₂ := L) hF hT h]
  omega

/-- **Integrality of the microstalk shift.** For a transverse test graph the positive
index equals `(inertiaIndex F L T + dim L - dim (F ⊓ L)) / 2`. -/
theorem two_mul_microstalkShift_of_disjoint (hF : σ.IsIsotropic F) (hL : σ.IsLagrangian L)
    (hT : σ.IsIsotropic T) (h : IsCompl F T) (hd : Disjoint L T) :
    2 * (σ.microstalkShift L h : ℤ) =
      σ.inertiaIndex F L T + finrank ℝ L - finrank ℝ ↥(F ⊓ L) := by
  rw [two_mul_microstalkShift hF hL hT, hd.eq_bot, finrank_bot, Nat.cast_zero, sub_zero]

/-- Changing transverse tests changes the shift by half the difference of the inertia
indices. -/
theorem microstalkShift_sub_microstalkShift (hF : σ.IsIsotropic F) (hL : σ.IsLagrangian L)
    (hT : σ.IsIsotropic T) (hT' : σ.IsIsotropic T') (h : IsCompl F T) (h' : IsCompl F T')
    (hd : Disjoint L T) (hd' : Disjoint L T') :
    (σ.microstalkShift L h : ℤ) - σ.microstalkShift L h' =
      (σ.inertiaIndex F L T - σ.inertiaIndex F L T') / 2 := by
  have ht := two_mul_microstalkShift_of_disjoint hF hL hT h hd
  have ht' := two_mul_microstalkShift_of_disjoint hF hL hT' h' hd'
  omega

end TauCeti.SymplecticForm
