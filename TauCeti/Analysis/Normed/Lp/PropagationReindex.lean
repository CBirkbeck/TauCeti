/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.Propagation
public import TauCeti.Analysis.Normed.Lp.LeftTranslation
public import Mathlib.Algebra.Group.Action.TypeTags
public import Mathlib.Analysis.Normed.Group.Int

/-!
# Propagation of coordinate permutations

Reindexing moves a point mass exactly as far as its index moves. In particular the bilateral
shift on integer-indexed sequences has propagation growing linearly in both directions.
-/

public section

open scoped ENNReal

namespace ContinuousLinearMap

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (𝕜 E : Type*) [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]

/-- The propagation of a coordinate permutation is its supremal displacement. -/
theorem propagation_lpCongrLeft {X : Type*} [EDist X] (e : X ≃ X) :
    propagation
        (LinearIsometryEquiv.lpCongrLeft p 𝕜 E e).toContinuousLinearEquiv.toContinuousLinearMap =
      ⨆ x, edist x (e x) := by
  classical
  apply le_antisymm
  · refine propagation_le_iff.mpr fun x y v h ↦ ?_
    simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.lpCongrLeft_single]
    exact lp.single_apply_ne _ _ _ fun he ↦ h.not_ge (he ▸ le_iSup (fun z ↦ edist z (e z)) x)
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine iSup_le fun x ↦ edist_le_propagation (v := v) ?_
    simpa using hv

/-- The integer power of the bilateral shift by one has propagation the absolute value
of its exponent, including for negative powers. -/
theorem propagation_leftTranslation_one_zpow (k : ℤ) :
    propagation
        (lp.leftTranslation p 𝕜 (X := ℤ) (E := E)
          (Multiplicative.ofAdd (1 : ℤ)) ^ k).toContinuousLinearEquiv.toContinuousLinearMap =
      ‖k‖ₑ := by
  rw [← map_zpow, lp.leftTranslation_eq_lpCongrLeft, propagation_lpCongrLeft]
  have h : Multiplicative.ofAdd (1 : ℤ) ^ k = Multiplicative.ofAdd k := by
    apply Multiplicative.toAdd.injective
    simp
  simp [h, eDist_eq_eNorm_sub]

end ContinuousLinearMap
