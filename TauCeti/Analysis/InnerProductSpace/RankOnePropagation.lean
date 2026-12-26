/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Propagation
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Propagation of rank-one operators

The input and output supports of a rank-one operator control its propagation. For a
nonzero operator, finite propagation is equivalent to boundedness of both supports.
-/

public section

open scoped ENNReal
open InnerProductSpace

namespace ContinuousLinearMap

variable {X : Type*} {E : X → Type*} [∀ x, NormedAddCommGroup (E x)]
  (𝕜 : Type*) [RCLike 𝕜] [∀ x, InnerProductSpace 𝕜 (E x)] (u v : lp E 2)

/-- A propagation bound for a rank-one operator bounds exactly the distances from
the support of the input functional to the support of the output vector. -/
theorem propagation_rankOne_le_iff [EDist X] {r : ℝ≥0∞} :
    (rankOne 𝕜 u v).propagation ≤ r ↔ ∀ x, v x ≠ 0 → ∀ y, u y ≠ 0 → edist x y ≤ r := by
  classical
  constructor
  · intro h x hx y hy
    refine le_trans (edist_le_propagation (v := v x) ?_) h
    rw [rankOne_apply, lp.inner_single_right, FunLike.coe_smul, Pi.smul_apply]
    exact smul_ne_zero (inner_self_ne_zero.mpr hx) hy
  · intro h
    refine propagation_le_iff.mpr fun x y w hxy => ?_
    rw [rankOne_apply, lp.inner_single_right, FunLike.coe_smul, Pi.smul_apply]
    by_cases hx : v x = 0
    · simp [hx]
    have hy : u y = 0 := Classical.byContradiction fun hy => hxy.not_ge (h x hx y hy)
    rw [hy, smul_zero]

/-- A rank-one operator has finite propagation precisely when one factor vanishes
or both factors have bounded support. -/
theorem propagation_rankOne_lt_top_iff [PseudoMetricSpace X] :
    (rankOne 𝕜 u v).propagation < ⊤ ↔ u = 0 ∨ v = 0 ∨
      Bornology.IsBounded {y | u y ≠ 0} ∧ Bornology.IsBounded {x | v x ≠ 0} := by
  constructor
  · intro h
    by_cases hu : u = 0
    · exact Or.inl hu
    by_cases hv : v = 0
    · exact Or.inr (Or.inl hv)
    obtain ⟨a, ha⟩ := not_forall.mp (fun e => hv (lp.ext (funext e)) : ¬ ∀ x, v x = 0)
    obtain ⟨b, hb⟩ := not_forall.mp (fun e => hu (lp.ext (funext e)) : ¬ ∀ y, u y = 0)
    have bound := (propagation_rankOne_le_iff 𝕜 u v).mp le_rfl
    refine Or.inr (Or.inr ⟨(Metric.isBounded_closedBall (x := a)
      (r := (rankOne 𝕜 u v).propagation.toReal)).subset ?_,
      (Metric.isBounded_closedBall (x := b)
      (r := (rankOne 𝕜 u v).propagation.toReal)).subset ?_⟩)
    · intro y hy
      rw [Metric.mem_closedBall, dist_comm, dist_edist]
      exact ENNReal.toReal_mono h.ne (bound a ha y hy)
    · intro x hx
      rw [Metric.mem_closedBall, dist_edist]
      exact ENNReal.toReal_mono h.ne (bound x hx b hb)
  · rintro (rfl | rfl | ⟨hu, hv⟩)
    · simp
    · simp
    refine lt_of_le_of_lt ((propagation_rankOne_le_iff 𝕜 u v).mpr ?_)
      (lt_top_iff_ne_top.mpr (hv.union hu).ediam_ne_top)
    exact fun x hx y hy => Metric.edist_le_ediam_of_mem (Or.inl hx) (Or.inr hy)

end ContinuousLinearMap
