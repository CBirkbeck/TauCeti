/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Finsupp.Multiset

/-!
# Pairing equal entries in a multiset

A multiset splits into two equal halves exactly when every multiplicity is even.
Filtering first restricts the pairing requirement to a chosen class of entries.
-/

namespace Multiset

variable {α : Type*} [DecidableEq α]

/-- A multiset is a double exactly when each entry occurs an even number of times. -/
public theorem even_iff_count (s : Multiset α) : Even s ↔ ∀ a, Even (s.count a) := by
  constructor
  · rintro ⟨t, rfl⟩ a
    exact ⟨t.count a, count_add a t t⟩
  · intro h
    refine ⟨(s.toFinsupp.mapRange (· / 2) rfl).toMultiset, Multiset.ext.mpr fun a ↦ ?_⟩
    rw [count_add, Finsupp.count_toMultiset, Finsupp.mapRange_apply, toFinsupp_apply]
    obtain ⟨k, hk⟩ := h a
    omega

/-- The selected entries can be paired with equal partners exactly when each selected
value has even multiplicity in the original multiset. -/
public theorem even_filter_iff (s : Multiset α) (p : α → Prop) [DecidablePred p] :
    Even (s.filter p) ↔ ∀ a, p a → Even (s.count a) := by
  rw [even_iff_count]
  apply forall_congr'
  intro a
  by_cases ha : p a <;> simp [ha]

end Multiset
