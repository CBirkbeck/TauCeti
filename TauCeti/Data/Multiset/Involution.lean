/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Basic

/-!
# Pairing constituents under an involution

For a formal sum of simple Arthur parameters, take the multiset of its constituents with
multiplicity and let `f` be duality or conjugate duality. Stability means exactly that the
sum splits into self-dual terms and pairs of mutually dual non-self-dual terms. Repeated
occurrences are paired separately. Only the action on the given constituents matters.
-/

public section

namespace Multiset

/-- A multiset stable under an involution splits into fixed points and two-element orbits,
with multiplicity. The multiset `p` selects one entry from each pair of occurrences. -/
theorem map_eq_self_iff_exists_pairs {α : Type*} {f : α → α} {s : Multiset α}
    (hf : ∀ a ∈ s, f (f a) = a) :
    s.map f = s ↔ ∃ t p : Multiset α, (∀ a ∈ t, f a = a) ∧
      (∀ a ∈ p, f a ≠ a) ∧ s = t + p + p.map f := by
  constructor
  · induction s using Multiset.strongInductionOn with
    | _ s ih =>
      intro hs
      by_cases h : ∀ a ∈ s, f a = a
      · exact ⟨s, 0, h, by simp, by simp⟩
      push Not at h
      obtain ⟨a, ha, hn⟩ := h
      have hfa := hf a ha
      have hm := mem_map_of_mem f ha
      rw [hs] at hm
      obtain ⟨u, rfl⟩ := exists_cons_of_mem ha
      obtain ⟨v, rfl⟩ := exists_cons_of_mem ((mem_cons.mp hm).resolve_left hn)
      rw [map_cons, map_cons, hfa, cons_swap (f a) a, cons_inj_right, cons_inj_right] at hs
      have hv : v < a ::ₘ f a ::ₘ v := lt_trans (lt_cons_self _ _) (lt_cons_self _ _)
      obtain ⟨t, p, ht, hp, rfl⟩ := ih v hv (fun x hx => hf x (mem_of_le hv.le hx)) hs
      refine ⟨t, a ::ₘ p, ht, ?_, ?_⟩
      · simpa only [forall_mem_cons] using And.intro hn hp
      · rw [map_cons, add_cons a, cons_add, add_cons]
  · rintro ⟨t, p, ht, _, rfl⟩
    have h₁ : t.map f = t := (map_congr rfl ht : t.map f = t.map id).trans t.map_id
    have h₂ : (p.map f).map f = p := by
      rw [map_map]
      exact (map_congr (g := id) rfl fun a ha =>
        hf a (mem_add.mpr (.inl (mem_add.mpr (.inr ha))))).trans p.map_id
    rw [map_add, map_add, h₁, h₂, Multiset.add_assoc, Multiset.add_comm (p.map f),
      ← Multiset.add_assoc]

end Multiset
