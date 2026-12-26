/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.DirectedMetric.Geodesic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.EReal.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Algebra.BigOperators.Fin

/-!
# Dirichlet length of a parabola

On each subinterval the Dirichlet cost of the chord exceeds the negative energy
by one third of the cube of the time increment. Equal subdivisions drive the
total excess to zero.
-/

public section

open Filter Topology

namespace TauCeti

/-- Exact error in the Dirichlet partition sum for the path `r ↦ r²`. -/
theorem sum_dirichletMetric_sq {n : ℕ} {τ : Fin (n + 1) → ℝ} (hτ : Monotone τ) :
    ∑ i : Fin n, dirichletMetric ((τ i.castSucc) ^ 2, τ i.castSucc)
      ((τ i.succ) ^ 2, τ i.succ) =
      ↑((-4 / 3 * (τ (Fin.last n) ^ 3 - τ 0 ^ 3) +
        ∑ i : Fin n, (τ i.succ - τ i.castSucc) ^ 3 / 3 : ℝ)) := by
  have step (i : Fin n) :
      dirichletMetric ((τ i.castSucc) ^ 2, τ i.castSucc) ((τ i.succ) ^ 2, τ i.succ) =
        ↑((-4 / 3 * (τ i.succ ^ 3 - τ i.castSucc ^ 3) +
          (τ i.succ - τ i.castSucc) ^ 3 / 3 : ℝ)) := by
    rcases (hτ (Fin.castSucc_lt_succ (i := i)).le).eq_or_lt with h | h
    · simp [h, dirichletMetric_self]
    rw [dirichletMetric_of_lt h, EReal.coe_eq_coe_iff]
    have := sub_pos.mpr h
    field_simp
    ring
  simp only [step, ← EReal.coe_finsetSum, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Fin.sum_univ_succ_sub_castSucc (fun i => τ i ^ 3)]

/-- On equal subdivisions the excess over the negative energy decays quadratically. -/
theorem directedPathLength_dirichletMetric_sq_le {s t : ℝ} (hst : s < t) (n : ℕ) :
    directedPathLength dirichletMetric (fun r => r ^ 2) s t ≤
      ↑((-4 / 3 * (t ^ 3 - s ^ 3) + (t - s) ^ 3 / 3 * (1 / ((n : ℝ) + 1)) ^ 2 : ℝ)) := by
  let τ (i : Fin (n + 2)) := s + i.val * (t - s) / ((n : ℝ) + 1)
  have hm : StrictMono τ := fun _ _ hij =>
    add_lt_add_right (div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (sub_pos.mpr hst)) (by positivity)) _
  have hs : τ 0 = s := by simp [τ]
  have ht : τ (Fin.last (n + 1)) = t := by
    simp only [τ, Fin.val_last, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  refine (directedPathLength_le_sum hm hs ht).trans_eq ?_
  rw [sum_dirichletMetric_sq hm.monotone, hs, ht, EReal.coe_eq_coe_iff]
  have step (i : Fin (n + 1)) : τ i.succ - τ i.castSucc = (t - s) / ((n : ℝ) + 1) := by
    simp only [τ, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  simp only [step, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp

/-- The Dirichlet length of the parabola is its negative energy, in particular
`-4/3` on the unit interval. -/
theorem directedPathLength_dirichletMetric_sq {s t : ℝ} (hst : s < t) :
    directedPathLength dirichletMetric (fun r => r ^ 2) s t =
      ↑((-4 / 3 * (t ^ 3 - s ^ 3) : ℝ)) := by
  apply le_antisymm
  · have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).const_mul
      ((t - s) ^ 3 / 3)
    have hlim := h.const_add (-4 / 3 * (t ^ 3 - s ^ 3))
    simpa using ge_of_tendsto (EReal.tendsto_coe.mpr hlim)
      (Eventually.of_forall (directedPathLength_dirichletMetric_sq_le hst))
  · refine le_directedPathLength_iff.mpr fun n τ hm hs ht => ?_
    rw [sum_dirichletMetric_sq hm.monotone, hs, ht, EReal.coe_le_coe_iff]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      div_nonneg (pow_nonneg (sub_nonneg.mpr (hm Fin.castSucc_lt_succ).le) _) (by positivity))

end TauCeti
