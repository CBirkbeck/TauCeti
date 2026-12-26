/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Multiset.Even
public import Mathlib.Algebra.Ring.Parity

/-!
# Trivial-character blocks for split odd special orthogonal groups

For the symplectic dual group, a block of the trivial character tensored with the
irreducible representation of SL₂ of dimension b has the wrong sign exactly for odd b.
Recording blocks by dimension, the parity test therefore asks whether the odd entries
can be paired with equal partners. These examples check the sign condition alone.
-/

namespace TauCeti.Examples.RepresentationTheory.ArthurParameter

/-- The single block of dimension 2n has the required symplectic sign. -/
example (n : ℕ) : Even (({2 * n} : Multiset ℕ).filter Odd) := by
  rw [Multiset.even_filter_iff]
  intro a ha
  obtain ⟨k, rfl⟩ := ha
  have hne : 2 * k + 1 ≠ 2 * n := by omega
  simp [hne]

/-- Among the two-block sums of dimensions 2n − 1 and 1, only the rank-one sum passes.
The two copies of the same orthogonal block then pair with each other. -/
example (n : ℕ) : Even (({2 * n - 1, 1} : Multiset ℕ).filter Odd) ↔ n = 1 := by
  rw [Multiset.even_filter_iff]
  constructor
  · intro h
    have he := h 1 odd_one
    by_contra hn
    have hne : 1 ≠ 2 * n - 1 := by omega
    simp [Multiset.count_cons_of_ne hne] at he
  · rintro rfl a _
    exact ⟨Multiset.count a {1}, by simp [Multiset.count_cons, Multiset.count_singleton]⟩

end TauCeti.Examples.RepresentationTheory.ArthurParameter
