/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.LastPassage.Basic
public import TauCeti.Probability.Distributions.Gaussian.MeanVariance
import TauCeti.Probability.Distributions.Gaussian.PositivePart

/-!
# Gaussian lower bound for last passage

Staying on either of two lines gives a lower bound that only depends on their endpoint
increments. For independent Brownian motions on $[0,t]$ these increments have mean zero
and variance $t$, so the two competing paths alone contribute a lower bound of $√(t/π)$
to the expected value whenever the passage value is integrable.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℝ} {v : ℝ≥0}

/-- Expected maximum of two independent real Gaussians with the same law, including
the case of zero variance. -/
theorem ProbabilityTheory.IndepFun.integral_max_gaussianReal {X Y : Ω → ℝ}
    (h : IndepFun X Y P) (hX : HasLaw X (gaussianReal m v) P)
    (hY : HasLaw Y (gaussianReal m v) P) :
    ∫ ω, max (X ω) (Y ω) ∂P = m + √(v / π) := by
  have hx := hX.hasGaussianLaw.integrable
  have hy := hY.hasGaussianLaw.integrable
  have hd : HasLaw (Y - X) (gaussianReal 0 (v + v)) P := by
    refine ⟨(hy.sub hx).aemeasurable, ?_⟩
    simpa only [sub_eq_add_neg, add_neg_cancel] using
      gaussianReal_add_gaussianReal_of_indepFun h.symm.neg_right hY (gaussianReal_neg hX)
  let c := √((v : ℝ) + v)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hmap : (gaussianReal 0 1).map (c * ·) = gaussianReal 0 (v + v) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.sq_sqrt (by positivity))
  have hp : ∫ ω, max (Y ω - X ω) 0 ∂P = √(v / π) := by
    rw [show (fun ω ↦ max (Y ω - X ω) 0) = (fun z ↦ max z 0) ∘ (Y - X) from rfl,
      hd.integral_comp (by fun_prop), ← hmap, integral_map (by fun_prop) (by fun_prop)]
    have hscale (z : ℝ) : max (c * z) 0 = c * max z 0 := by
      rw [mul_max_of_nonneg _ _ hc, mul_zero]
    simp only [hscale, integral_const_mul]
    have hz := TauCeti.Probability.integral_max_sub_gaussianReal 0
    simp only [sub_zero, zero_mul, gaussianPDFReal_def, NNReal.coe_one, mul_one,
      zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero] at hz
    rw [hz, ← div_eq_mul_inv]
    unfold c
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    ring
  have he (ω : Ω) : max (X ω) (Y ω) = max (Y ω - X ω) 0 + X ω := by
    rw [← max_add_add_right, sub_add_cancel, zero_add, max_comm]
  have hi : Integrable (fun ω ↦ max (Y ω - X ω) 0) P :=
    (hy.sub hx).sup (integrable_zero _ _ _)
  simp_rw [he]
  rw [integral_add hi hx, hp, hX.integral_gaussianReal, add_comm]

namespace TauCeti.LastPassage

/-- Two lines with independent, identically distributed Gaussian increments suffice
for the lower bound. The other lines can be dependent and need not be Gaussian. -/
theorem le_integral_value_of_gaussianReal {n : ℕ} {f : Ω → Fin (n + 1) → ℝ → ℝ}
    {x y : ℝ} {i j : Fin (n + 1)} (hxy : x ≤ y)
    (hb : ∀ᵐ ω ∂P, BddAbove (pathWeight (f ω) '' jumpTimes n x y))
    (hv : Integrable (fun ω ↦ value (f ω) x y) P)
    (hi : HasLaw (fun ω ↦ f ω i y - f ω i x) (gaussianReal m v) P)
    (hj : HasLaw (fun ω ↦ f ω j y - f ω j x) (gaussianReal m v) P)
    (h : IndepFun (fun ω ↦ f ω i y - f ω i x) (fun ω ↦ f ω j y - f ω j x) P) :
    m + √(v / π) ≤ ∫ ω, value (f ω) x y ∂P := by
  rw [← h.integral_max_gaussianReal hi hj]
  refine integral_mono_ae ((hi.hasGaussianLaw.integrable).sup
    (hj.hasGaussianLaw.integrable)) hv ?_
  filter_upwards [hb] with ω hω
  exact max_le (sub_le_value hxy hω i) (sub_le_value hxy hω j)

end TauCeti.LastPassage
