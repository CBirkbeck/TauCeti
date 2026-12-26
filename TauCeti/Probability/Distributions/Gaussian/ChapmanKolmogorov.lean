/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.PDF
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# The Chapman–Kolmogorov identity for real Gaussian densities

Write `p_v(a, x)` for the density at `x` of the Gaussian law of mean `a` and variance `v`, Mathlib's
`gaussianPDFReal a v x`. By `TauCeti.Probability.gaussianPDFReal_mul_gaussianPDFReal`, the product
`p_v(a, x) p_w(x, b)` is `p_{v+w}(a, b)` times a Gaussian density in the intermediate point `x`, of
mean `(w a + v b) / (v + w)`. This file integrates the product, and the product times `x`, over the
intermediate point.

## Main results

* `TauCeti.Probability.integral_gaussianPDFReal_mul_gaussianPDFReal`: the Chapman–Kolmogorov
  identity `∫ p_v(a, x) p_w(x, b) dx = p_{v+w}(a, b)` for nonzero `v` and `w`.
* `TauCeti.Probability.integral_mul_gaussianPDFReal_mul_gaussianPDFReal`: for nonzero `v` and `w`,
  `∫ x p_v(a, x) p_w(x, b) dx = (w a + v b) / (v + w) p_{v+w}(a, b)`.
* `TauCeti.Probability.integral_gaussianPDFReal_mul_gaussianPDFReal_sq`: the square integral
  `∫ (p_v(a, x) p_w(x, b))² dx = (4 π √(v w))⁻¹ p_{(v+w)/2}(a, b)`, and
  `TauCeti.Probability.lintegral_eNorm_gaussianPDFReal_mul_gaussianPDFReal_sq_le`, a bound for it
  that does not depend on `a` and `b`; for the variances `c s` and `c (t - s)`, `0 < s < t`, it is a
  multiple of `(s (t - s))^(-1/2)`
  (`TauCeti.Probability.lintegral_eNorm_gaussianPDFReal_mul_gaussianPDFReal_sq_le_of_mem_Ioo`).
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace TauCeti.Probability

/-- The product `x ↦ p_v(a, x) p_w(x, b)` of two Gaussian densities is integrable. -/
theorem integrable_gaussianPDFReal_mul_gaussianPDFReal (a b : ℝ) (v w : ℝ≥0) :
    Integrable fun x ↦ gaussianPDFReal a v x * gaussianPDFReal x w b := by
  simp_rw [gaussianPDFReal_mul_gaussianPDFReal]
  exact (integrable_gaussianPDFReal _ _).const_mul _

/-- **The Chapman–Kolmogorov identity** `∫ p_v(a, x) p_w(x, b) dx = p_{v+w}(a, b)` for Gaussian
densities of nonzero variances. -/
theorem integral_gaussianPDFReal_mul_gaussianPDFReal (a b : ℝ) {v w : ℝ≥0} (hv : v ≠ 0)
    (hw : w ≠ 0) :
    ∫ x, gaussianPDFReal a v x * gaussianPDFReal x w b = gaussianPDFReal a (v + w) b := by
  simp_rw [gaussianPDFReal_mul_gaussianPDFReal]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ (by positivity), mul_one]

/-- The product `x ↦ x p_v(a, x) p_w(x, b)` is integrable. -/
theorem integrable_mul_gaussianPDFReal_mul_gaussianPDFReal (a b : ℝ) (v w : ℝ≥0) :
    Integrable fun x ↦ x * (gaussianPDFReal a v x * gaussianPDFReal x w b) := by
  simp_rw [gaussianPDFReal_mul_gaussianPDFReal, mul_left_comm _ (gaussianPDFReal a _ b)]
  simpa using (integrable_eval_mul_gaussianPDFReal _ _ .X).const_mul _

/-- The first moment of the product of two Gaussian densities of nonzero variances over the
intermediate point: `∫ x p_v(a, x) p_w(x, b) dx = (w a + v b) / (v + w) p_{v+w}(a, b)`. -/
theorem integral_mul_gaussianPDFReal_mul_gaussianPDFReal (a b : ℝ) {v w : ℝ≥0} (hv : v ≠ 0)
    (hw : w ≠ 0) :
    ∫ x, x * (gaussianPDFReal a v x * gaussianPDFReal x w b) =
      (w * a + v * b) / (v + w) * gaussianPDFReal a (v + w) b := by
  simp_rw [gaussianPDFReal_mul_gaussianPDFReal, mul_left_comm _ (gaussianPDFReal a _ b)]
  rw [integral_const_mul, integral_mul_gaussianPDFReal _ (by positivity), mul_comm]

/-- The square of a Gaussian density is a multiple of the density of half the variance:
`p_v(a, x)² = (2 √(π v))⁻¹ p_{v/2}(a, x)`. For `v = 0` both sides are `0`. -/
theorem sq_gaussianPDFReal (a x : ℝ) (v : ℝ≥0) :
    gaussianPDFReal a v x ^ 2 = (2 * √(π * v))⁻¹ * gaussianPDFReal a (v / 2) x := by
  simp only [gaussianPDFReal, NNReal.coe_div, NNReal.coe_ofNat]
  have hconst : ((√(2 * π * v))⁻¹) ^ 2 = (2 * √(π * v))⁻¹ * (√(2 * π * (v / 2)))⁻¹ := by
    rw [show 2 * π * ((v : ℝ) / 2) = π * v by ring, inv_pow, Real.sq_sqrt (by positivity),
      ← mul_inv]
    congr 1
    linear_combination (-2) * Real.mul_self_sqrt (show 0 ≤ π * (v : ℝ) by positivity)
  have hexp : rexp (-(x - a) ^ 2 / (2 * v)) ^ 2 = rexp (-(x - a) ^ 2 / (2 * (v / 2))) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [mul_pow, hconst, hexp, mul_assoc]

/-- The product of two Gaussian transition densities is square integrable in the intermediate
point. -/
theorem integrable_gaussianPDFReal_mul_gaussianPDFReal_sq (a b : ℝ) (v w : ℝ≥0) :
    Integrable fun x ↦ (gaussianPDFReal a v x * gaussianPDFReal x w b) ^ 2 := by
  simp_rw [mul_pow, sq_gaussianPDFReal, mul_mul_mul_comm _ (gaussianPDFReal a _ _)]
  exact (integrable_gaussianPDFReal_mul_gaussianPDFReal a b _ _).const_mul _

/-- The square integral of the product of two Gaussian transition densities over the intermediate
point: `∫ (p_v(a, x) p_w(x, b))² dx = (4 π √(v w))⁻¹ p_{(v+w)/2}(a, b)`. For `v = 0` or `w = 0` both
sides are `0`. -/
theorem integral_gaussianPDFReal_mul_gaussianPDFReal_sq (a b : ℝ) (v w : ℝ≥0) :
    ∫ x, (gaussianPDFReal a v x * gaussianPDFReal x w b) ^ 2 =
      (4 * π * √(v * w))⁻¹ * gaussianPDFReal a ((v + w) / 2) b := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  simp_rw [mul_pow, sq_gaussianPDFReal, mul_mul_mul_comm _ (gaussianPDFReal a _ _)]
  rw [integral_const_mul, integral_gaussianPDFReal_mul_gaussianPDFReal a b (by positivity)
    (by positivity), ← add_div]
  have hsqrt : √(π * v) * √(π * w) = π * √(v * w) := by
    rw [← Real.sqrt_mul (by positivity), show π * (v : ℝ) * (π * w) = π ^ 2 * (v * w) by ring,
      Real.sqrt_sq_mul, abs_of_pos pi_pos]
  rw [← mul_inv]
  congr 2
  linear_combination 4 * hsqrt

/-- The square integral of the product of two Gaussian transition densities over the intermediate
point is at most `(4 π √(v w))⁻¹ (√(π (v + w)))⁻¹`, uniformly in the endpoints. -/
theorem lintegral_eNorm_gaussianPDFReal_mul_gaussianPDFReal_sq_le (a b : ℝ) (v w : ℝ≥0) :
    ∫⁻ x, ‖gaussianPDFReal a v x * gaussianPDFReal x w b‖ₑ ^ 2 ≤
      ENNReal.ofReal ((4 * π * √(v * w))⁻¹ * (√(π * (v + w)))⁻¹) := by
  simp only [Real.enorm_sq_eq_ofReal_sq]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_gaussianPDFReal_mul_gaussianPDFReal_sq _ _ _ _) (.of_forall fun _ ↦ sq_nonneg _),
    integral_gaussianPDFReal_mul_gaussianPDFReal_sq]
  gcongr
  refine (gaussianPDFReal_le _ _ _).trans_eq ?_
  push_cast
  congr 2
  ring

/-- The heat kernel form of
`TauCeti.Probability.lintegral_eNorm_gaussianPDFReal_mul_gaussianPDFReal_sq_le`: for `0 < s < t`,
the square integral over the intermediate point of the product of the centred densities of variances
`c (t - s)` and `c s` is at most a constant times `(s (t - s))^(-1/2)`. -/
theorem lintegral_eNorm_gaussianPDFReal_mul_gaussianPDFReal_sq_le_of_mem_Ioo {c s t : ℝ}
    (hc : 0 < c) (hs : s ∈ Set.Ioo 0 t) (x w : ℝ) :
    ∫⁻ y, ‖gaussianPDFReal 0 (c * (t - s)).toNNReal (x - y) *
        gaussianPDFReal 0 (c * s).toNNReal (y - w)‖ₑ ^ 2 ≤
      ENNReal.ofReal ((4 * π * c)⁻¹ * (√(π * (c * t)))⁻¹) *
        ENNReal.ofReal (√(s * (t - s)))⁻¹ := by
  have hs' : 0 < t - s := sub_pos.2 hs.2
  have h (y : ℝ) : gaussianPDFReal 0 (c * (t - s)).toNNReal (x - y) *
        gaussianPDFReal 0 (c * s).toNNReal (y - w) =
      gaussianPDFReal w (c * s).toNNReal y * gaussianPDFReal y (c * (t - s)).toNNReal x := by
    simp only [gaussianPDFReal_sub, zero_add]
    ring
  simp only [h]
  have hsqrt : √(c * s * (c * (t - s))) = c * √(s * (t - s)) := by
    rw [show c * s * (c * (t - s)) = c ^ 2 * (s * (t - s)) by ring, Real.sqrt_sq_mul,
      abs_of_pos hc]
  refine (lintegral_eNorm_gaussianPDFReal_mul_gaussianPDFReal_sq_le _ _ _ _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), coe_toNNReal _ (mul_pos hc hs.1).le,
    coe_toNNReal _ (mul_pos hc hs').le, hsqrt, ← mul_add, add_sub_cancel]
  congr 1
  ring

end TauCeti.Probability
