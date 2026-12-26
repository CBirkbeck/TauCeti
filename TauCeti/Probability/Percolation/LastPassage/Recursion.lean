/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.LastPassage.Basic
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Order.Fin.Basic

/-!
# Recursion and composition of last passage values

A path across `n + 2` lines from time `x` to time `z` enters the last line at some time
`y ∈ [x, z]`. Before `y` it is a path across the first `n + 1` lines, and after `y` it collects the
increment of the last line. So for continuous lines the last passage value across `n + 2` lines is
the maximum over `y` of the value across the first `n + 1` lines from `x` to `y` plus the increment
of the last line from `y` to `z`.

By induction on the number of lines, last passage values compose: a path to time `y` on line `n`
followed by a path from time `y` on line `n` is a path across all the lines, so the sum of the two
last passage values is at most the value across all the lines.

## Main results

* `TauCeti.LastPassage.isMaxOn_pathWeight_succ_iff`: optimality of the prefix and last switch.
* `TauCeti.LastPassage.isGreatest_value_succ`: the recursion in the last line.
* `TauCeti.LastPassage.value_add_value_le`: composition, a reverse triangle inequality.

## References

* D. Dauvergne, J. Ortmann and B. Virág, *The directed landscape*, Acta Math. 229
  (2022), arXiv:1812.00309v7, §1.
* D. Dauvergne and B. Virág, *The scaling limit of the longest increasing subsequence*,
  arXiv:2104.08210v4, Example 1.5.
-/

public section

open Set

namespace TauCeti.LastPassage

variable {n : ℕ} {x y z : ℝ}

/-- Appending a later end time to admissible switching times gives admissible switching times for
one more line. -/
theorem snoc_mem_jumpTimes {σ : Fin (n + 2) → ℝ} (hσ : σ ∈ jumpTimes n x y) (hyz : y ≤ z) :
    (Fin.snoc σ z : Fin (n + 3) → ℝ) ∈ jumpTimes (n + 1) x z := by
  obtain ⟨h0, h1, hm⟩ := mem_jumpTimes.mp hσ
  exact mem_jumpTimes.mpr ⟨by simpa using h0, Fin.snoc_last .., Fin.monotone_snoc hm fun i ↦
    (h1 ▸ hm i.le_last).trans hyz⟩

/-- Dropping the end time from admissible switching times gives admissible switching times up to the
entrance time of the last line. -/
theorem init_mem_jumpTimes {τ : Fin (n + 3) → ℝ} (hτ : τ ∈ jumpTimes (n + 1) x z) :
    (fun i ↦ τ i.castSucc) ∈ jumpTimes n x (τ (Fin.last (n + 1)).castSucc) := by
  obtain ⟨h0, -, hm⟩ := mem_jumpTimes.mp hτ
  exact mem_jumpTimes.mpr ⟨h0, rfl, hm.comp Fin.strictMono_castSucc.monotone⟩

/-- The weight of a path is its weight across all lines but the last plus the increment of the last
line. -/
theorem pathWeight_succ (f : Fin (n + 2) → ℝ → ℝ) (τ : Fin (n + 3) → ℝ) :
    pathWeight f τ = pathWeight (fun i ↦ f i.castSucc) (fun i ↦ τ i.castSucc) +
      (f (Fin.last _) (τ (Fin.last _)) - f (Fin.last _) (τ (Fin.last (n + 1)).castSucc)) := by
  simp only [pathWeight_def, Fin.sum_univ_castSucc (n := n + 1), Fin.succ_castSucc, Fin.succ_last]

/-- A path is optimal exactly when its prefix is optimal up to the last switch and that
switch maximizes the recursive objective. Only the prefix weights need to be bounded
above at each possible switch, with no continuity assumption on the last line. -/
theorem isMaxOn_pathWeight_succ_iff {f : Fin (n + 2) → ℝ → ℝ} {τ : Fin (n + 3) → ℝ}
    (hτ : τ ∈ jumpTimes (n + 1) x z)
    (hb : ∀ y ∈ Icc x z, BddAbove (pathWeight (fun i ↦ f i.castSucc) '' jumpTimes n x y)) :
    IsMaxOn (pathWeight f) (jumpTimes (n + 1) x z) τ ↔
      IsMaxOn (pathWeight (fun i ↦ f i.castSucc))
        (jumpTimes n x (τ (Fin.last (n + 1)).castSucc)) (fun i ↦ τ i.castSucc) ∧
      IsMaxOn (fun y ↦ value (fun i ↦ f i.castSucc) x y +
        (f (Fin.last _) z - f (Fin.last _) y)) (Icc x z) (τ (Fin.last (n + 1)).castSucc) := by
  have ht := mem_Icc_of_mem_jumpTimes hτ (Fin.last (n + 1)).castSucc
  rw [isMaxOn_pathWeight_iff_value_eq (init_mem_jumpTimes hτ) (hb _ ht)]
  constructor
  · intro h
    have hub (y) (hy : y ∈ Icc x z) :
        value (fun i ↦ f i.castSucc) x y + (f (Fin.last _) z - f (Fin.last _) y) ≤
          pathWeight f τ := by
      apply le_sub_iff_add_le.mp
      apply value_le hy.1
      intro σ hσ
      apply le_sub_iff_add_le.mpr
      simpa [pathWeight_succ, (mem_jumpTimes.mp hσ).2.1] using
        h (snoc_mem_jumpTimes hσ hy.2)
    have heq := hub _ ht
    rw [pathWeight_succ, (mem_jumpTimes.mp hτ).2.1] at heq
    have hp := (le_of_add_le_add_right heq).antisymm
      (pathWeight_le_value (init_mem_jumpTimes hτ) (hb _ ht))
    refine ⟨hp, fun y hy ↦ ?_⟩
    change _ ≤ _
    simpa only [hp, pathWeight_succ, (mem_jumpTimes.mp hτ).2.1] using hub y hy
  · rintro ⟨hp, h⟩ σ hσ
    change pathWeight f σ ≤ pathWeight f τ
    have hs := mem_Icc_of_mem_jumpTimes hσ (Fin.last (n + 1)).castSucc
    rw [pathWeight_succ, pathWeight_succ, (mem_jumpTimes.mp hσ).2.1,
      (mem_jumpTimes.mp hτ).2.1, ← hp]
    exact (add_le_add_left (pathWeight_le_value (init_mem_jumpTimes hσ) (hb _ hs)) _).trans (h hs)

/-- **Recursion for last passage values.** For continuous lines and `x ≤ z`, the last passage
value across `n + 2` lines from `x` to `z` is the maximum over the entrance time `y ∈ [x, z]` of the
last line of the value across the first `n + 1` lines from `x` to `y` plus the increment of the last
line from `y` to `z`. -/
theorem isGreatest_value_succ {f : Fin (n + 2) → ℝ → ℝ} (hxz : x ≤ z)
    (hf : ∀ i, ContinuousOn (f i) (Icc x z)) :
    IsGreatest ((fun y ↦ value (fun i ↦ f i.castSucc) x y +
      (f (Fin.last _) z - f (Fin.last _) y)) '' Icc x z) (value f x z) := by
  obtain ⟨τ, hτ, hmax, hval⟩ := exists_isMaxOn_pathWeight hxz hf
  have hb (y) (hy : y ∈ Icc x z) :=
    bddAbove_image_pathWeight (n := n) (x := x) (y := y) (f := fun i ↦ f i.castSucc)
      fun i ↦ (hf i.castSucc).mono (Icc_subset_Icc_right hy.2)
  obtain ⟨hp, hs⟩ := (isMaxOn_pathWeight_succ_iff hτ hb).mp hmax
  have ht := mem_Icc_of_mem_jumpTimes hτ (Fin.last (n + 1)).castSucc
  rw [hval, pathWeight_succ, (mem_jumpTimes.mp hτ).2.1,
    ← value_eq_of_isMaxOn (init_mem_jumpTimes hτ) hp]
  exact ⟨⟨_, ht, rfl⟩, forall_mem_image.mpr fun _ hy ↦ hs hy⟩

/-- For continuous lines and `x ≤ y ≤ z`, staying on the last line after time `y` cannot beat the
last passage value. -/
theorem value_add_sub_le {f : Fin (n + 1) → ℝ → ℝ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hf : ∀ i, ContinuousOn (f i) (Icc x z)) :
    value f x y + (f (Fin.last n) z - f (Fin.last n) y) ≤ value f x z := by
  cases n with
  | zero => simp [value_single, hxy, hxy.trans hyz]
  | succ n =>
    obtain ⟨w, hw, h⟩ := (isGreatest_value_succ hxy
      fun i ↦ (hf i).mono (Icc_subset_Icc_right hyz)).1
    have h' := (isGreatest_value_succ (hxy.trans hyz) hf).2
      (mem_image_of_mem _ (Icc_subset_Icc_right hyz hw))
    dsimp only at h h'
    linarith

/-- **Composition of last passage values.** For a sequence of continuous lines and `x ≤ y ≤ z`, a
path across the lines `0, …, n` from `x` to `y` followed by a path across the lines `n, …, n + m`
from `y` to `z` cannot beat the last passage value across the lines `0, …, n + m` from `x` to
`z`. -/
theorem value_add_value_le {f : ℕ → ℝ → ℝ} (n m : ℕ) (hxy : x ≤ y) (hyz : y ≤ z)
    (hf : ∀ i ≤ n + m, ContinuousOn (f i) (Icc x z)) :
    value (fun i : Fin (n + 1) ↦ f i) x y + value (fun j : Fin (m + 1) ↦ f (n + j)) y z ≤
      value (fun i : Fin (n + m + 1) ↦ f i) x z := by
  induction m generalizing z with
  | zero =>
    simpa [value_single _ hyz] using value_add_sub_le (f := fun i : Fin (n + 1) ↦ f i) hxy hyz
      fun i ↦ hf i (by omega)
  | succ m ih =>
    rw [← Nat.add_assoc] at hf ⊢
    obtain ⟨w, hw, h⟩ := (isGreatest_value_succ (f := fun j : Fin (m + 2) ↦ f (n + j)) hyz
      fun j ↦ (hf _ (by omega)).mono (Icc_subset_Icc_left hxy)).1
    have h₁ := ih hw.1 fun i hi ↦ (hf i (by omega)).mono (Icc_subset_Icc_right hw.2)
    have h₂ := (isGreatest_value_succ (f := fun i : Fin (n + m + 2) ↦ f i) (hxy.trans hyz)
      fun i ↦ hf i (by omega)).2 (mem_image_of_mem _ ⟨hxy.trans hw.1, hw.2⟩)
    simp only [Fin.val_castSucc, Fin.val_last, ← Nat.add_assoc] at h h₂
    linarith

end TauCeti.LastPassage
