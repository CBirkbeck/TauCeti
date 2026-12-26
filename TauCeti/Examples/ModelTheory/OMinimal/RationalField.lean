/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Definability
public import TauCeti.ModelTheory.OMinimal.Basic
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.ModelTheory.OMinimal.OneVariable
import TauCeti.ModelTheory.OMinimal.Semialgebraic

/-!
# The field of rational numbers is not o-minimal

The set `{x ∈ ℚ | x ^ 2 < 2}` is bounded and nonempty but has no least upper bound in `ℚ`, so it is
not a finite union of points and open intervals with endpoints in `ℚ ∪ {±∞}`. Hence addition and
multiplication are not both definable in any o-minimal structure on `ℚ`, and the subsets of `ℚⁿ`
definable with parameters in the field `ℚ` are not the definable sets of an o-minimal structure.
-/

public section

open FirstOrder Set

namespace TauCeti.OMinimalStructure

/-- In `ℚ` the set `{x | x ^ 2 < 2}` has no least upper bound. -/
private theorem not_isLUB_setOf_sq_lt_two (s : ℚ) : ¬ IsLUB {x : ℚ | x ^ 2 < 2} s := by
  intro hs
  have hs0 : 0 ≤ s := hs.1 (by norm_num : (0 : ℚ) ^ 2 < 2)
  rcases lt_trichotomy (s ^ 2) 2 with h | h | h
  · obtain ⟨q, hq, hsq, hq2⟩ := exists_rat_pow_btwn two_ne_zero h two_pos
    exact (lt_of_pow_lt_pow_left₀ 2 hq.le (by simpa using hsq)).not_ge (hs.1 (by simpa using hq2))
  · refine irrational_sqrt_two ⟨s, ?_⟩
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq zero_le_two (by exact_mod_cast hs0)]
    exact_mod_cast h.symm
  · obtain ⟨q, hq, h2q, hqs⟩ := exists_rat_pow_btwn two_ne_zero h (two_pos.trans h)
    refine (lt_of_pow_lt_pow_left₀ 2 hs0 (by simpa using hqs)).not_ge (hs.2 fun x hx => ?_)
    exact (lt_of_pow_lt_pow_left₀ 2 hq.le (hx.trans (by simpa using h2q))).le

/-- No o-minimal structure on `ℚ` has both a definable addition and a definable multiplication. -/
theorem not_definable_add_and_definable_mul_rat (S : OMinimalStructure ℚ) :
    ¬ (S.Definable 3 {x | x 2 = x 0 + x 1} ∧ S.Definable 3 {x | x 2 = x 0 * x 1}) := by
  rintro ⟨hadd, hmul⟩
  have hdef : S.Definable 1 {x : Fin 1 → ℚ | x 0 ∈ {t : ℚ | t ^ 2 < 2}} := by
    convert definable_setOf_eval_pos hadd hmul (.C 2 - .X 0 ^ 2 : MvPolynomial (Fin 1) ℚ) using 2
    ext x
    simp
  obtain ⟨s, hs⟩ := hdef.exists_isLUB ⟨0, by simp⟩
    ⟨2, fun x (hx : x ^ 2 < 2) => by nlinarith⟩
  exact not_isLUB_setOf_sq_lt_two s hs

/-- **The field `ℚ` is not o-minimal.** No o-minimal structure on `ℚ` contains all the sets
definable with parameters in the language of rings. -/
theorem not_forall_definable_of_setDefinable_ring_rat (S : OMinimalStructure ℚ) :
    letI := Ring.compatibleRingOfRing ℚ
    ¬ ∀ (n : ℕ) (s : Set (Fin n → ℚ)), (univ : Set ℚ).Definable Language.ring s →
      S.Definable n s := by
  let _ := Ring.compatibleRingOfRing ℚ
  intro h
  have hterm (t : Language.ring.Term (Fin 3)) :
      S.Definable 3 {x | x 2 = t.realize x} :=
    h _ _ ((DefinableFun.proj _).ofPred_eq (t.definableFun_realize.mono (empty_subset _)))
  exact S.not_definable_add_and_definable_mul_rat
    ⟨by simpa using hterm (.var 0 + .var 1), by simpa using hterm (.var 0 * .var 1)⟩

end TauCeti.OMinimalStructure
