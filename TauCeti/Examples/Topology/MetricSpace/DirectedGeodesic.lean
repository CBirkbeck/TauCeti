/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.DirectedMetric.Geodesic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

/-!
# A directed geodesic whose restriction is not geodesic

A value of negative infinity between the endpoints forces every path to attain that
value. The metric can still distinguish affine from nonaffine paths on a subinterval.
-/

public section

namespace TauCeti

open Set

/-- The Dirichlet metric with all off-diagonal steps starting before time zero
assigned negative infinity. The diagonal retains value zero. -/
noncomputable def truncatedDirichletMetric (p q : ℝ × ℝ) : EReal :=
  if p.2 < 0 ∧ p ≠ q then ⊥ else dirichletMetric p q

/-- Suppressing steps from negative times preserves the reverse triangle inequality. -/
theorem isNegativeDirectedMetric_truncatedDirichletMetric :
    IsNegativeDirectedMetric truncatedDirichletMetric where
  self p := by simp [truncatedDirichletMetric]
  ne_top p q := by
    unfold truncatedDirichletMetric
    split
    · exact bot_ne_top
    · exact isNegativeDirectedMetric_dirichletMetric.ne_top p q
  triangle p q r := by
    by_cases hpq : p = q
    · subst q
      simp [truncatedDirichletMetric]
    by_cases hp : p.2 < 0
    · simp [truncatedDirichletMetric, hp, hpq]
    by_cases hq : q.2 < 0
    · have h := dirichletMetric_of_not_lt (not_lt.mpr (hq.le.trans (le_of_not_gt hp))) hpq
      simp [truncatedDirichletMetric, hp, h]
    simpa [truncatedDirichletMetric, hp, hq] using
      isNegativeDirectedMetric_dirichletMetric.triangle p q r

/-- On a nontrivial interval every path starting before zero is geodesic.
For later starts precisely the affine paths are geodesic. -/
theorem isDirectedGeodesic_truncatedDirichletMetric_iff
    {γ : ℝ → ℝ} {s t : ℝ} (hst : s < t) :
    IsDirectedGeodesic truncatedDirichletMetric γ s t ↔
      s < 0 ∨ ∀ r ∈ Icc s t, γ r = γ s + (r - s) / (t - s) * (γ t - γ s) := by
  by_cases hs : s < 0
  · have h : truncatedDirichletMetric (γ s, s) (γ t, t) = ⊥ := by
      simp [truncatedDirichletMetric, hs, hst.ne]
    rw [isDirectedGeodesic_iff, h, eq_bot_iff]
    exact iff_of_true ((directedPathLength_le _ _ hst).trans_eq h) (Or.inl hs)
  have hlen : directedPathLength truncatedDirichletMetric γ s t =
      directedPathLength dirichletMetric γ s t := by
    rw [directedPathLength_def, directedPathLength_def]
    refine iInf_congr fun n => iInf_congr fun τ => iInf_congr fun hτ =>
      iInf_congr fun h₀ => iInf_congr fun _ => Finset.sum_congr rfl fun i _ => ?_
    have hi : 0 ≤ τ i.castSucc := (le_of_not_gt hs).trans (h₀ ▸ hτ.monotone (Fin.zero_le _))
    simp [truncatedDirichletMetric, hi.not_gt]
  rw [or_iff_right hs, ← isDirectedGeodesic_dirichletMetric_iff hst,
    isDirectedGeodesic_iff, hlen, isDirectedGeodesic_iff]
  simp [truncatedDirichletMetric, hs]

/-- The parabola is geodesic from time −1 to 1 but its restriction to [0, 1] is not. -/
theorem isDirectedGeodesic_sq_not_restrict :
    IsDirectedGeodesic truncatedDirichletMetric (fun r => r ^ 2) (-1) 1 ∧
      ¬ IsDirectedGeodesic truncatedDirichletMetric (fun r => r ^ 2) 0 1 := by
  rw [isDirectedGeodesic_truncatedDirichletMetric_iff (by norm_num),
    isDirectedGeodesic_truncatedDirichletMetric_iff zero_lt_one]
  refine ⟨Or.inl (by norm_num), fun h => ?_⟩
  have hm := h.resolve_left (lt_irrefl _) (1 / 2) (by norm_num [mem_Icc])
  norm_num at hm

end TauCeti
