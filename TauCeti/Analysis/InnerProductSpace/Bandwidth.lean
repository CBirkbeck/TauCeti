/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Lp.Propagation

/-!
# Bandwidth and propagation

For scalar ℓ² spaces a single matrix coefficient detects the whole block between
two coordinates. On the integers this identifies propagation bounds with the usual
bandwidth condition on a doubly infinite matrix.
-/

public section

open scoped ENNReal

namespace ContinuousLinearMap

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A scalar ℓ² operator has propagation at most `r` exactly when its matrix
coefficients vanish beyond distance `r` from input to output. -/
theorem propagation_le_iff_inner_single_eq_zero {X : Type*} [EDist X] [d : DecidableEq X]
    {T : lp (fun _ : X => 𝕜) 2 →L[𝕜] lp (fun _ : X => 𝕜) 2} {r : ℝ≥0∞} :
    T.propagation ≤ r ↔ ∀ i j : X, r < edist j i →
      inner 𝕜 (lp.single 2 i 1) (T (lp.single 2 j 1)) = 0 := by
  cases Subsingleton.elim (Classical.typeDecidableEq X) d
  classical
  simp only [propagation_le_iff, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
  refine ⟨fun h i j hij => h j i 1 hij, fun h j i v hij => ?_⟩
  have hv : lp.single (E := fun _ : X => 𝕜) 2 j v = v • lp.single 2 j 1 := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [hv, map_smul, FunLike.coe_smul, Pi.smul_apply]
  exact (congrArg (v • ·) (h i j hij)).trans (smul_zero v)

/-- Propagation at most `N` on ℓ² of the integers is equivalent to vanishing
outside the central band of `2 * N + 1` diagonals. -/
theorem propagation_le_iff_bandwidth
    {T : lp (fun _ : ℤ => 𝕜) 2 →L[𝕜] lp (fun _ : ℤ => 𝕜) 2} {N : ℕ} :
    T.propagation ≤ N ↔ ∀ i j : ℤ, N < (i - j).natAbs →
      inner 𝕜 (lp.single 2 i 1) (T (lp.single 2 j 1)) = 0 := by
  rw [propagation_le_iff_inner_single_eq_zero]
  have h (i j : ℤ) : edist j i = ((i - j).natAbs : ℝ≥0∞) := by
    rw [edist_comm, edist_dist, Int.dist_eq, ← Int.cast_sub, ← Int.cast_abs,
      ← Int.natCast_natAbs, Int.cast_natCast, ENNReal.ofReal_natCast]
  simp only [h, Nat.cast_lt]

end ContinuousLinearMap
