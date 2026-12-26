/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Galois
public import TauCeti.Topology.Algebra.Group.Semidirect.Product
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.GroupTheory.SemidirectProduct.CyclicTwo
import TauCeti.GroupTheory.SemidirectProduct
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# The complex L-group of the real norm-one torus

For the norm-one torus of ℂ over ℝ, the two embeddings of ℂ give the split coordinates
over ℂ, interchanged by Galois. On the kernel of multiplication the interchange sends
`(z, z⁻¹)` to `(z⁻¹, z)`. Thus the character lattice and its dual both carry the sign
action. We use this explicit description of the dual torus to construct the two forms
of its complex L-group on points.

The Weil form is the semidirect product of the complex units by the real Weil group,
acting through its Galois quotient. The map to the finite form replaces the Weil
coordinate by its Galois image. In the Weil form, every lift of the quaternionic
generator acts by inversion on the dual torus, even though its Weil norm is one.

## References

* A. Borel, *Automorphic L-functions*, §§2–3.
* C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*,
  §2.1.
-/

public section

noncomputable section

open SemidirectProduct Topology Algebra.IsQuadraticExtension
open TauCeti.ClassFieldTheory TauCeti.ClassFieldTheory.WeilGroupReal

namespace TauCeti.Langlands.RealNormOneTorus

/-- The Galois action on the complex dual torus of the real norm-one torus. -/
def galoisAction : Gal(ℂ/ℝ) →* MulAut ℂˣ :=
  (inversionAction ℂˣ).comp
    (zmodMulEquivOfGenerator (g := Complex.conjAe) (fun _ ↦ by simp)
      (card_algEquiv_eq_two ℝ ℂ)).symm.toMonoidHom

/-- Complex conjugation acts on the dual torus by inversion. -/
@[simp]
theorem galoisAction_conjAe : galoisAction Complex.conjAe = MulEquiv.inv ℂˣ := by
  simp [galoisAction]

/-- Both Galois automorphisms act continuously on the dual torus. -/
@[fun_prop]
theorem continuous_galoisAction (σ : Gal(ℂ/ℝ)) : Continuous (galoisAction σ) := by
  rcases algEquiv_eq_one_or_eq ℝ ℂ conjAe_ne_one σ with rfl | rfl
  · simpa using (continuous_id : Continuous (id : ℂˣ → ℂˣ))
  · rw [galoisAction_conjAe]
    exact continuous_inv

/-- The complex points of the finite form of the L-group for the splitting field ℂ. -/
abbrev FiniteLGroup := ℂˣ ⋊[galoisAction] Gal(ℂ/ℝ)

/-- The Weil form of the L-group of the real norm-one torus. -/
abbrev WeilLGroup := ℂˣ ⋊[galoisAction.comp toGalois] WeilGroupReal

/-- The product topology makes the finite form a topological group. -/
instance : IsTopologicalGroup FiniteLGroup :=
  isTopologicalGroup_of_continuous_action
    (continuous_prod_of_discrete_left.mpr continuous_galoisAction)

/-- The product topology makes the Weil form a topological group. -/
instance : IsTopologicalGroup WeilLGroup := by
  apply isTopologicalGroup_comp_of_discrete
  · rw [MonoidHom.coe_ofClass]
    exact map_continuous toGalois
  · exact continuous_galoisAction

/-- The comparison from the Weil form to the finite form over ℂ. -/
def toFinite : WeilLGroup →ₜ* FiniteLGroup where
  toMonoidHom := SemidirectProduct.map (MonoidHom.id _) toGalois
    (by simp)
  continuous_toFun := continuous_map continuous_id toGalois.continuous

/-- The comparison leaves the dual torus coordinate unchanged. -/
@[simp]
theorem toFinite_left (x : WeilLGroup) : (toFinite x).left = x.left := by
  simp [toFinite]

/-- On the Weil coordinate the comparison is the Galois projection. -/
@[simp]
theorem toFinite_right (x : WeilLGroup) : (toFinite x).right = toGalois x.right := by
  simp [toFinite]

/-- The comparison is the identity on the dual torus. -/
@[simp]
theorem toFinite_inl (z : ℂˣ) : toFinite (inl z) = inl z := by
  ext <;> simp

/-- The comparison carries the canonical section to the Galois section. -/
@[simp]
theorem toFinite_inr (w : WeilGroupReal) : toFinite (inr w) = inr (toGalois w) := by
  ext <;> simp

/-- The finite form has the quotient topology from the Weil form. -/
theorem isOpenQuotientMap_toFinite : IsOpenQuotientMap toFinite := by
  rw [toFinite, ContinuousMonoidHom.coe_mk]
  exact isOpenQuotientMap_map .id isOpenQuotientMap_toGalois

/-- The kernel consists of the complex Weil subgroup in the section. -/
theorem ker_toFinite :
    toFinite.ker = (inr.comp includeComplex).range := by
  simp only [toFinite, ker_map_id_left, ← ContinuousMonoidHom.coe_toMonoidHom,
    ker_toGalois, MonoidHom.map_range]

/-- Every lift of an element in the other coset, in particular of `j`, inverts the dual torus. -/
theorem mul_inl_mul_inv_of_right_notMem_range {x : WeilLGroup}
    (hx : x.right ∉ includeComplex.range) (z : ℂˣ) :
    x * inl z * x⁻¹ = inl z⁻¹ := by
  rw [mul_inl_mul_inv_of_comm]
  simp [toGalois_eq_conjAe_iff.mpr (coe_norm_neg_iff.mpr hx)]

/-- A lift commutes with a dual torus element exactly when it lies over the complex
Weil subgroup or the torus element has square one. -/
theorem commute_inl_iff (x : WeilLGroup) (z : ℂˣ) :
    Commute x (inl z) ↔ x.right ∈ includeComplex.range ∨ z ^ 2 = 1 := by
  rw [commute_iff_eq, ← mul_inv_eq_iff_eq_mul]
  by_cases hx : x.right ∈ includeComplex.range
  · rw [mul_inl_mul_inv_of_comm]
    simp [toGalois_eq_one_iff.mpr hx, hx]
  · rw [mul_inl_mul_inv_of_right_notMem_range hx, inl_inj, or_iff_right hx,
      sq, mul_eq_one_iff_inv_eq]

/-- The section at `j` commutes precisely with the two-torsion of the dual torus. -/
@[simp]
theorem commute_inr_j_inl_iff (z : ℂˣ) :
    Commute (inr j : WeilLGroup) (inl z) ↔ z ^ 2 = 1 := by
  rw [commute_inl_iff, right_inr, or_iff_right j_notMem_range_includeComplex]

/-- A continuous character of the complex Weil group occurs as the dual coordinate
of a continuous section over the real Weil group exactly when it kills the real units.
Indeed the squares from the other coset account for the negative real units, and
triviality on real units supplies both relations for extending with value `inr j`. -/
theorem exists_section_iff_trivial_on_real (χ : ℂˣ →ₜ* ℂˣ) :
    (∃ φ : WeilGroupReal →ₜ* WeilLGroup, (∀ w, (φ w).right = w) ∧
      ∀ z, (φ (includeComplex z)).left = χ z) ↔
      ∀ r : ℝˣ, χ (Units.map (algebraMap ℝ ℂ : ℝ →* ℂ) r) = 1 := by
  let ι := Units.map (algebraMap ℝ ℂ : ℝ →* ℂ)
  constructor
  · rintro ⟨φ, hφ, hχ⟩ r
    have h (w : WeilGroupReal) (hw : w ∉ includeComplex.range) :
        χ (ι (WeilGroupReal.norm w)) = 1 := by
      rw [← hχ, ← sq_eq_norm_of_notMem_range_includeComplex hw, map_pow, sq]
      simp [hφ, toGalois_eq_conjAe_iff.mpr (coe_norm_neg_iff.mpr hw)]
    obtain ⟨w, rfl⟩ := norm_surjective r
    obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := exists_includeComplex_or_j_mul w
    · have hj := h (j * includeComplex z) (j_mul_includeComplex_notMem_range_includeComplex z)
      rw [map_mul, map_mul, map_mul, h j j_notMem_range_includeComplex, one_mul] at hj
      exact hj
    · exact h _ (j_mul_includeComplex_notMem_range_includeComplex z)
  · intro h
    let f : ℂˣ →* WeilLGroup :=
      { toFun := fun z ↦ ⟨χ z, includeComplex z⟩
        map_one' := by ext <;> simp
        map_mul' := by intros; ext <;> simp }
    have hs : (inr j : WeilLGroup) ^ 2 = f (-1) := by
      have hm : χ (-1) = 1 := by simpa [ι] using h (-1)
      rw [← map_pow, j_sq]
      ext <;> simp [f, hm]
    have hc (z : ℂˣ) : (inr j : WeilLGroup) * f z = f (star z) * inr j := by
      have hn : star z * z = ι (Units.map (Complex.normSq : ℂ →* ℝ) z) := by
        ext
        simp [ι, Complex.normSq_eq_conj_mul_self]
      have hz : χ (star z) = (χ z)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← map_mul, hn, h]
      ext <;> simp [f, hz, includeComplex_mul_j]
    let φ := WeilGroupReal.lift f (inr j) hs hc
    have hφ : Continuous φ := by
      rw [continuous_iff_continuous_comp_includeComplex, lift_comp_includeComplex]
      exact χ.continuous.semidirectProduct_mk continuous_includeComplex
    refine ⟨⟨φ, hφ⟩, ?_, fun z ↦ congrArg left (lift_includeComplex (hg := hs) (hgf := hc) z)⟩
    intro w
    obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := exists_includeComplex_or_j_mul w <;>
      change (φ _).right = _ <;> simp [φ, f, lift_includeComplex, lift_j]

/- In the direct product, a square of order two coming from an element conjugate
to its inverse is uniquely determined. -/
private theorem sq_eq_of_isConj_inv {x : ℂˣ × WeilGroupReal}
    (hc : IsConj x x⁻¹) (hne : x ^ 2 ≠ 1) (hsq : (x ^ 2) ^ 2 = 1) :
    x ^ 2 = (1, includeComplex (-1)) := by
  have hf := isConj_iff_eq.mp ((MonoidHom.fst ℂˣ WeilGroupReal).map_isConj hc)
  have h₁ : (x ^ 2).1 = 1 := by
    rw [Prod.pow_fst, sq, mul_eq_one_iff_eq_inv]
    simpa using hf
  have h₂ : (x ^ 2).2 ^ 2 = 1 := by rw [← Prod.pow_snd, hsq, Prod.snd_one]
  have hmem : (x ^ 2).2 ∈ includeComplex.range :=
    of_not_not fun h ↦ sq_ne_one_of_notMem_range_includeComplex h h₂
  obtain ⟨z, hz⟩ := hmem
  rw [← hz, ← map_pow, ← map_one includeComplex, includeComplex_inj] at h₂
  have hz' := congrArg Units.val h₂
  rw [Units.val_pow_eq_pow_val, Units.val_one, sq_eq_one_iff] at hz'
  rcases hz' with h | h
  · rw [Units.val_eq_one.mp h, map_one] at hz
    exact (hne (Prod.ext h₁ hz.symm)).elim
  · exact Prod.ext h₁ (hz.symm.trans (congrArg includeComplex (Units.ext h)))

/-- The Weil form is not even abstractly isomorphic to the direct product. The two
copies of the imaginary unit, one in the dual torus and one in the complex Weil
subgroup, are conjugate to their inverses and have distinct nontrivial squares. -/
theorem not_nonempty_mulEquiv_prod : ¬Nonempty (WeilLGroup ≃* ℂˣ × WeilGroupReal) := by
  rintro ⟨e⟩
  let i := Units.mk0 Complex.I Complex.I_ne_zero
  have hi : i ^ 2 = -1 := Units.ext (by simp [i])
  have hstar : star i = i⁻¹ := Units.ext (by simp [i])
  have hn : (-1 : ℂˣ) ≠ 1 := by
    intro h
    have := congrArg Units.val h
    norm_num at this
  have hl : IsConj (inl i : WeilLGroup) (inl i)⁻¹ := by
    refine isConj_iff.mpr ⟨inr j, ?_⟩
    rw [mul_inl_mul_inv_of_right_notMem_range (by simpa using j_notMem_range_includeComplex),
      map_inv]
  have hr : IsConj (inr (includeComplex i) : WeilLGroup) (inr (includeComplex i))⁻¹ := by
    rw [← map_inv]
    apply MonoidHom.map_isConj
    exact isConj_iff.mpr ⟨j, by rw [j_mul_includeComplex_mul_inv_j, hstar, map_inv]⟩
  have H (ι : ℂˣ →* WeilLGroup) (hinj : Function.Injective ι)
      (hc : IsConj (ι i) (ι i)⁻¹) : e (ι (-1)) = (1, includeComplex (-1)) := by
    have hs : ι i ^ 2 = ι (-1) := by rw [← map_pow, hi]
    rw [← hs, map_pow]
    apply sq_eq_of_isConj_inv
    · simpa using e.toMonoidHom.map_isConj hc
    · rw [← map_pow, hs, ← map_one e, ← map_one ι]
      exact (e.injective.comp hinj).ne hn
    · simp only [← map_pow, hi, neg_sq, one_pow, map_one]
  have he := e.injective ((H inl inl_injective hl).trans
    (H (inr.comp includeComplex) (inr_injective.comp includeComplex_injective) hr).symm)
  exact hn (by simpa using congrArg left he)

end TauCeti.Langlands.RealNormOneTorus
