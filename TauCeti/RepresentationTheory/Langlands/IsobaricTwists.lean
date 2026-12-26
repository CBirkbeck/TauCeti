/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.TwistString

/-!
# Isobaric twists with cuspidal labels

In the combinatorial part of Mok, §2.3, (2.3.1) and (2.3.6), keep each unitary cuspidal
label attached to its doubled exponents. This lets us recover a full multiset of blocks
and detect stability under duality from the twists. The analytic identification of the
label and exponent of a twist is separate.
-/

public section

namespace TauCeti.Langlands

open Multiset

variable {α : Type*}

/-- Expand each block (cuspidal label, dimension minus one) with its multiplicity. -/
def isobaricTwists (s : Multiset (α × ℕ)) : Multiset (α × ℤ) :=
  s.bind fun p => (twistString p.2).map (Prod.mk p.1)

private theorem count_label [DecidableEq α] {β : Type*} [DecidableEq β]
    (s : Multiset (α × β)) (a : α) (b : β) :
    (s.filterMap fun p => if p.1 = a then some p.2 else none).count b = s.count (a, b) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    obtain ⟨x, y⟩ := p
    by_cases h : x = a
    · simp [h, ih, count_cons]
    · simp [h, Ne.symm h, ih]

/-- Each label separately sees exactly the strings of the blocks carrying that label. -/
theorem filterMap_isobaricTwists [DecidableEq α] (s : Multiset (α × ℕ)) (a : α) :
    ((isobaricTwists s).filterMap fun p => if p.1 = a then some p.2 else none) =
      (s.filterMap fun p => if p.1 = a then some p.2 else none).bind twistString := by
  rw [isobaricTwists, filterMap_bind, bind_filterMap]
  apply Multiset.bind_congr
  intro p _
  by_cases h : p.1 = a
  · simp [filterMap_map, Function.comp_def, h]
  · have hn : (twistString p.2).filterMap (fun _ => (none : Option ℤ)) = 0 :=
      eq_zero_of_forall_notMem (by simp)
    simp [filterMap_map, Function.comp_def, h, hn]

/-- Even with repeated blocks, the twists recover all labels and dimensions together. -/
theorem isobaricTwists_injective : Function.Injective (isobaricTwists (α := α)) := by
  classical
  intro s t h
  ext ⟨a, n⟩
  rw [← count_label, ← count_label]
  congr 1
  apply eq_of_count_bind_twistString_eq
  intro k
  rw [← filterMap_isobaricTwists, ← filterMap_isobaricTwists, h]

/-- Dualizing each twist expands the blocks with dual labels. -/
theorem map_isobaricTwists (d : α → α) (s : Multiset (α × ℕ)) :
    (isobaricTwists s).map (Prod.map d Neg.neg) = isobaricTwists (s.map (Prod.map d id)) := by
  rw [isobaricTwists, isobaricTwists, map_bind, bind_map]
  apply Multiset.bind_congr
  intro p _
  rw [map_map, show Prod.map d Neg.neg ∘ Prod.mk p.1 = Prod.mk (d p.1) ∘ Neg.neg from rfl,
    ← map_map]
  suffices (twistString p.2).map Neg.neg = twistString p.2 by rw [this]; rfl
  apply (Nodup.ext ((nodup_twistString _).map (by intro x y h; omega))
    (nodup_twistString _)).mpr
  intro k
  simp only [mem_map, mem_twistString]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro hk
    exact ⟨-k, by omega, neg_neg _⟩

/-- Duality on labels and negation on exponents detect stability of the original blocks.
The label map can be either ordinary or conjugate duality. -/
theorem map_isobaricTwists_eq_self_iff (d : α → α) (s : Multiset (α × ℕ)) :
    (isobaricTwists s).map (Prod.map d Neg.neg) = isobaricTwists s ↔
      s.map (Prod.map d id) = s := by
  rw [map_isobaricTwists, isobaricTwists_injective.eq_iff]

end TauCeti.Langlands
