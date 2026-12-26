/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.Normed.Lp.Propagation

/-!
# Zero propagation and diagonal operators

On a scalar ℓᵖ space over an extended metric space, zero propagation characterizes bounded
multiplication operators for finite exponent. The coefficient at each index is recovered
by testing the operator on the corresponding unit vector.
-/

public section

open scoped lp ENNReal

namespace ContinuousLinearMap

variable {X 𝕜 : Type*} [NontriviallyNormedField 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A bounded multiplication operator has zero propagation, even at infinite exponent. -/
@[simp]
theorem propagation_diagonalCLM [PseudoEMetricSpace X] (d : ℓ^∞(X, 𝕜)) :
    (lp.diagonalCLM (p := p) d).propagation = 0 := by
  classical
  refine nonpos_iff_eq_zero.mp (propagation_le_iff.mpr fun x y v h => ?_)
  rw [lp.diagonalCLM_single]
  exact lp.single_apply_ne _ _ _ fun e => by simp [e] at h

/-- At finite exponent, operators of zero propagation on scalar sequences are precisely
multiplication by unique bounded scalar families. -/
theorem propagation_eq_zero_iff_existsUnique_diagonalCLM [EMetricSpace X]
    (hp : p ≠ ⊤) (T : ℓ^p(X, 𝕜) →L[𝕜] ℓ^p(X, 𝕜)) :
    T.propagation = 0 ↔ ∃! d : ℓ^∞(X, 𝕜), T = lp.diagonalCLM d := by
  classical
  constructor
  · intro h
    have hp' : 0 < p := zero_lt_one.trans_le Fact.out
    let u : X → ℓ^p(X, 𝕜) := fun i => lp.single p i 1
    have hb : Memℓp (fun i => T (u i) i) ∞ := by
      refine memℓp_infty ⟨‖T‖, ?_⟩
      rintro _ ⟨i, rfl⟩
      refine (lp.norm_apply_le_norm hp'.ne' _ i).trans ?_
      simpa [u, lp.norm_single hp'] using T.le_opNorm (u i)
    refine ⟨⟨_, hb⟩, ?_, ?_⟩
    · ext f i
      have hz := (propagation_le_iff_forall_eq_zero hp).mp h.le (f - f i • u i) i
      have he : T (f - f i • u i) i = 0 := by
        apply hz
        intro j hj
        obtain rfl := edist_eq_zero.mp (nonpos_iff_eq_zero.mp hj)
        simp [u]
      rw [lp.diagonalCLM_apply]
      change T f i = T (u i) i * f i
      simpa [sub_eq_zero, mul_comm] using he
    · intro d hd
      ext i
      change d i = T (u i) i
      simp [hd, u]
  · rintro ⟨d, rfl, -⟩
    exact propagation_diagonalCLM d

end ContinuousLinearMap
