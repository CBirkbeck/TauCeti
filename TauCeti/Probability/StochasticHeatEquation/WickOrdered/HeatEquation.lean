/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.StochasticHeatEquation.WickOrdered.Duhamel
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import TauCeti.Analysis.SpecialFunctions.Beta.LIntegral
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.ChapmanKolmogorov

/-!
# Wick-ordered stochastic heat equations

We define the Wick-ordered mild solutions, over the times `(0, T]` and with a finite initial measure
`ς`, of two stochastic heat equations with multiplicative noise:

* the **planar equation** `∂ₜ u = ½ (α ∂₁² + ∂₂²) u + β u ξ`, where `ξ` is white noise on `ℝ²` that
  does not depend on time;
* the **one-dimensional equation** `∂ₜ u = ½ ∂ₓ² u + β u ξ`, where `ξ` is white noise on space-time
  `ℝ × ℝ`, time first.

Points `(x, t)` of the solutions are written space first. In both equations the stochastic integral
is the Skorokhod integral in `L¹` form, for an orthonormal basis of bounded functions. The product
`u ξ` is therefore Wick-ordered: the mean of a solution is the heat flow of `ς`
(`TauCeti.IsWickMildSolution.ae_integral_eq`), for every coupling `β`.

The heat kernel of `∂ₜ = ½ ∂ₓ²` on the line is Mathlib's `gaussianPDFReal 0 t.toNNReal`, the density
of the centred Gaussian law of variance `t`; the planar kernel is a product of two such densities.

## Main definitions

* `TauCeti.planarHeatKernel α t z`: the kernel of `∂ₜ = ½ (α ∂₁² + ∂₂²)`.
* `TauCeti.IsPlanarWickMildSolution P W b α β T ς u`: `u` solves the planar equation.
* `TauCeti.IsSpaceTimeWickMildSolution P W b β T ς u`: `u` solves the one-dimensional equation.

## Main results

* `TauCeti.isWickIntegrand_planar`, `TauCeti.isWickIntegrand_spaceTime`: the integrands
  of the two equations satisfy the assumptions of the general theory. In particular being a solution
  depends only on the class in `L¹` (`TauCeti.IsWickMildSolution.congr_ae`).
* `TauCeti.IsPlanarWickMildSolution.add_initial`, `TauCeti.IsSpaceTimeWickMildSolution.add_initial`,
  `TauCeti.IsPlanarWickMildSolution.smul_initial` and
  `TauCeti.IsSpaceTimeWickMildSolution.smul_initial`: solutions are linear in the initial measure.
* `TauCeti.memLp_two_duhamelIntegral_kernelFlow_planarHeatKernel` and
  `TauCeti.memLp_two_duhamelIntegrand_kernelFlow_gaussianPDFReal`: the integrands of the heat flow
  of a finite measure are square integrable.
* `TauCeti.IsIsonormal.isPlanarWickMildSolution_coupling_zero` and
  `TauCeti.IsIsonormal.isSpaceTimeWickMildSolution_coupling_zero`: for `β = 0` the heat flow of the
  initial measure is a solution, for every finite initial measure. It is the only one, by
  `TauCeti.IsWickMildSolution.ae_eq_of_coupling_zero`.

## References

* J. Quastel, A. Ramírez, B. Virág, *KPZ fluctuations in the planar stochastic heat equation*,
  Duke Math. J. 174 (2025), arXiv:2210.13607, Definitions 1 and 34.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TauCeti

open WickOrdered

/-! ### The heat kernels -/

/-- The anisotropic planar heat kernel, the kernel of `∂ₜ = ½ (α ∂₁² + ∂₂²)`: the density at `z` of
two independent centred Gaussian variables of variances `α t` and `t`. It is `0` for `t ≤ 0`. -/
noncomputable def planarHeatKernel (α t : ℝ) (z : ℝ × ℝ) : ℝ :=
  gaussianPDFReal 0 (α * t).toNNReal z.1 * gaussianPDFReal 0 t.toNNReal z.2

theorem planarHeatKernel_def (α t : ℝ) (z : ℝ × ℝ) :
    planarHeatKernel α t z =
      gaussianPDFReal 0 (α * t).toNNReal z.1 * gaussianPDFReal 0 t.toNNReal z.2 := (rfl)

theorem planarHeatKernel_nonneg (α t : ℝ) (z : ℝ × ℝ) : 0 ≤ planarHeatKernel α t z := by
  rw [planarHeatKernel_def]
  exact mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)

/-- The planar heat kernel vanishes at times `t ≤ 0`. -/
theorem planarHeatKernel_eq_zero_of_time_nonpos (α : ℝ) {t : ℝ} (ht : t ≤ 0) (z : ℝ × ℝ) :
    planarHeatKernel α t z = 0 := by
  simp [planarHeatKernel_def, toNNReal_of_nonpos ht]

/-- For `α ≤ 0` the variances `α t` and `t` are not both positive, and the kernel vanishes. -/
theorem planarHeatKernel_eq_zero_of_coeff_nonpos {α : ℝ} (hα : α ≤ 0) (t : ℝ) (z : ℝ × ℝ) :
    planarHeatKernel α t z = 0 := by
  rcases le_total 0 t with ht | ht
  · simp [planarHeatKernel_def, toNNReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hα ht)]
  · exact planarHeatKernel_eq_zero_of_time_nonpos α ht z

/-- The formula `(2 π t √α)⁻¹ exp (-z₁² / (2 α t) - z₂² / (2 t))` for the planar heat kernel. For
`α ≤ 0` both sides are `0`. -/
theorem planarHeatKernel_eq_inv_mul_exp (α : ℝ) {t : ℝ} (ht : 0 ≤ t) (z : ℝ × ℝ) :
    planarHeatKernel α t z =
      (2 * π * t * √α)⁻¹ * exp (-z.1 ^ 2 / (2 * α * t) - z.2 ^ 2 / (2 * t)) := by
  rcases le_or_gt α 0 with hα | hα
  · simp [planarHeatKernel_eq_zero_of_coeff_nonpos hα, sqrt_eq_zero_of_nonpos hα]
  rw [planarHeatKernel_def, gaussianPDFReal, gaussianPDFReal, coe_toNNReal _ (by positivity),
    coe_toNNReal _ ht, mul_mul_mul_comm, ← exp_add, ← mul_inv, ← sqrt_mul (by positivity),
    show 2 * π * (α * t) * (2 * π * t) = (2 * π * t) ^ 2 * α by ring, sqrt_mul (by positivity),
    sqrt_sq (by positivity)]
  ring_nf

theorem measurable_planarHeatKernel (α : ℝ) :
    Measurable (Function.uncurry (planarHeatKernel α)) := by
  have h := Probability.measurable_uncurry_gaussianPDFReal_toNNReal 0
  simp only [Function.uncurry_def, planarHeatKernel_def]
  exact (h.comp (f := fun a : ℝ × ℝ × ℝ ↦ (α * a.1, a.2.1)) (by fun_prop)).mul
    (h.comp (f := fun a : ℝ × ℝ × ℝ ↦ (a.1, a.2.2)) (by fun_prop))

/-- The planar heat kernel has mass at most `1`. -/
theorem lintegral_eNorm_planarHeatKernel_le_one (α t : ℝ) :
    ∫⁻ z, ‖planarHeatKernel α t z‖ₑ ≤ 1 := by
  have hm (v : ℝ≥0) : Measurable fun x ↦ ‖gaussianPDFReal 0 v x‖ₑ :=
    (measurable_gaussianPDFReal 0 v).eNorm
  simp only [planarHeatKernel_def, eNorm_mul]
  rw [Measure.volume_eq_prod, lintegral_prod_mul (hm _).aemeasurable (hm _).aemeasurable]
  exact mul_le_one (Probability.lintegral_eNorm_gaussianPDFReal_le_one _ _)
    (Probability.lintegral_eNorm_gaussianPDFReal_le_one _ _)

/-- For `α > 0` the planar heat kernel at a time `t > 0` has mass `1`. -/
theorem integral_planarHeatKernel_eq_one {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    ∫ z, planarHeatKernel α t z = 1 := by
  simp only [planarHeatKernel_def]
  rw [Measure.volume_eq_prod, integral_prod_mul,
    integral_gaussianPDFReal_eq_one 0 (toNNReal_pos.2 (mul_pos hα ht)).ne',
    integral_gaussianPDFReal_eq_one 0 (toNNReal_pos.2 ht).ne', mul_one]

/-- Against a finite measure the planar heat kernel is integrable. -/
theorem integrable_planarHeatKernel_sub (ς : Measure (ℝ × ℝ)) [IsFiniteMeasure ς] (α t : ℝ)
    (x : ℝ × ℝ) : Integrable (fun y ↦ planarHeatKernel α t (x - y)) ς := by
  refine .of_bound ((measurable_planarHeatKernel α).comp (f := fun y ↦ (t, x - y))
    (by fun_prop)).aestronglyMeasurable
      ((√(2 * π * (α * t).toNNReal))⁻¹ * (√(2 * π * t.toNNReal))⁻¹) (.of_forall fun y ↦ ?_)
  simp only [planarHeatKernel_def, norm_mul, norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  exact mul_le_mul (Probability.gaussianPDFReal_le _ _ _) (Probability.gaussianPDFReal_le _ _ _)
    (gaussianPDFReal_nonneg _ _ _) (by positivity)

/-- The square integral over the intermediate point of the product of the heat kernels at the times
`c (t - s)` and `c s` is at most a constant times `(s (t - s))^(-1/2)`. -/
private theorem lintegral_eNorm_gaussianPDFReal_mul_sq_le {c s t : ℝ} (hc : 0 < c)
    (hs : s ∈ Ioo 0 t) (x w : ℝ) :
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
  refine (Probability.lintegral_eNorm_gaussianPDFReal_mul_gaussianPDFReal_sq_le _ _ _ _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), coe_toNNReal _ (mul_pos hc hs.1).le,
    coe_toNNReal _ (mul_pos hc hs').le, ← mul_add, add_sub_cancel,
    show c * s * (c * (t - s)) = c ^ 2 * (s * (t - s)) by ring, sqrt_mul (by positivity),
    sqrt_sq hc.le, ← mul_assoc, mul_inv _ √_]
  ring_nf

/-! ### The planar equation -/

section Planar

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
  {b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ)))} {α β T : ℝ} {ς ς' : Measure (ℝ × ℝ)}
  {u v : (ℝ × ℝ) × ℝ → Ω → ℝ}

/-- **The planar Wick-ordered heat equation** `∂ₜ u = ½ (α ∂₁² + ∂₂²) u + β u ξ` on the times
`(0, T]`, with initial measure `ς` and white noise `W` on `ℝ²`: the integrable random field `u`, a
functional of the noise, satisfies for almost every `(x, t)`

`u (x, t) = ∫ q t (x - y) dς(y) + β ∫ (∫₀ᵗ q (t - s) (x - y) u (y, s) ds) dW(y)` almost surely,

where `q` is `TauCeti.planarHeatKernel α` and the integral against `W` is the Skorokhod integral for
the orthonormal basis `b` of bounded functions. The equation is meant for `α > 0`, `T > 0` and a
finite measure `ς`. -/
abbrev IsPlanarWickMildSolution (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ)))) (α β T : ℝ) (ς : Measure (ℝ × ℝ))
    (u : (ℝ × ℝ) × ℝ → Ω → ℝ) : Prop :=
  IsWickMildSolution P W b ((volume : Measure (ℝ × ℝ)).prod (volume.restrict (Ioc 0 T)))
    (duhamelIntegral (planarHeatKernel α)) β (kernelFlow (planarHeatKernel α) ς) u

/-- The integrand of the planar equation satisfies the assumptions of the general theory. -/
theorem isWickIntegrand_planar [SFinite P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (α T : ℝ) :
    IsWickIntegrand P W ((volume : Measure (ℝ × ℝ)).prod (volume.restrict (Ioc 0 T)))
      (duhamelIntegral (planarHeatKernel α)) :=
  isWickIntegrand_duhamelIntegral (measurable_planarHeatKernel α)
    (fun t _ ↦ lintegral_eNorm_planarHeatKernel_le_one α t) ENNReal.one_ne_top W

/-- Solutions of the planar equation for the same noise and basis add, together with their initial
measures. -/
theorem IsPlanarWickMildSolution.add_initial [SFinite P] [IsFiniteMeasure ς] [IsFiniteMeasure ς']
    (hW : ∀ n, Measurable (W (b n))) (hu : IsPlanarWickMildSolution P W b α β T ς u)
    (hv : IsPlanarWickMildSolution P W b α β T ς' v) :
    IsPlanarWickMildSolution P W b α β T (ς + ς') fun z ω ↦ u z ω + v z ω := by
  have h := IsWickMildSolution.add (isWickIntegrand_planar W α T) hW hu hv
  rwa [← kernelFlow_add_measure (fun z ↦ integrable_planarHeatKernel_sub ς α z.2 z.1)
    fun z ↦ integrable_planarHeatKernel_sub ς' α z.2 z.1] at h

/-- Multiplying a solution of the planar equation by `c ≥ 0` multiplies its initial measure by
`c`. -/
theorem IsPlanarWickMildSolution.smul_initial
    (hu : IsPlanarWickMildSolution P W b α β T ς u) (c : ℝ≥0) :
    IsPlanarWickMildSolution P W b α β T (c • ς) fun z ω ↦ c * u z ω := by
  have h := IsWickMildSolution.const_mul (duhamelIntegral_const_mul _) hu c
  rwa [← kernelFlow_smul_measure] at h

/-- **The Duhamel integral of the planar heat flow is square integrable**, at every point and for
every finite initial measure. With the integrability of
`TauCeti.WickOrdered.ae_integrable_duhamelIntegral_kernelFlow` this makes it a deterministic
integrand of the Skorokhod integral. -/
theorem memLp_two_duhamelIntegral_kernelFlow_planarHeatKernel (α : ℝ) (ς : Measure (ℝ × ℝ))
    [IsFiniteMeasure ς] (z : (ℝ × ℝ) × ℝ) :
    MemLp (duhamelIntegral (planarHeatKernel α) (kernelFlow (planarHeatKernel α) ς) z) 2 := by
  rcases le_or_gt α 0 with hα | hα
  · simp [funext (duhamelIntegral_def _ _ z), planarHeatKernel_eq_zero_of_coeff_nonpos hα]
  rcases le_or_gt z.2 0 with hz | hz
  · simp [funext (duhamelIntegral_def _ _ z), Ioo_eq_empty_of_le hz]
  let A (c : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((4 * π * c)⁻¹ * (√(π * (c * z.2)))⁻¹)
  let a (s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (√(s * (z.2 - s)))⁻¹
  refine memLp_two_duhamelIntegral_kernelFlow (measurable_planarHeatKernel α)
    (N := fun s ↦ A α * a s * (A 1 * a s)) (fun s hs w ↦ ?_) ?_
  · have hm (c x w : ℝ) : Measurable fun y ↦
        ‖gaussianPDFReal 0 (c * (z.2 - s)).toNNReal (x - y) *
          gaussianPDFReal 0 (c * s).toNNReal (y - w)‖ₑ ^ 2 :=
      (((measurable_gaussianPDFReal 0 _).comp (measurable_const_sub x)).mul
        ((measurable_gaussianPDFReal 0 _).comp (measurable_sub_const w))).eNorm.pow_const 2
    have h (y : ℝ × ℝ) :
        ‖planarHeatKernel α (z.2 - s) (z.1 - y) * planarHeatKernel α s (y - w)‖ₑ ^ 2 =
          ‖gaussianPDFReal 0 (α * (z.2 - s)).toNNReal (z.1.1 - y.1) *
              gaussianPDFReal 0 (α * s).toNNReal (y.1 - w.1)‖ₑ ^ 2 *
            ‖gaussianPDFReal 0 (1 * (z.2 - s)).toNNReal (z.1.2 - y.2) *
              gaussianPDFReal 0 (1 * s).toNNReal (y.2 - w.2)‖ₑ ^ 2 := by
      simp only [planarHeatKernel_def, Prod.fst_sub, Prod.snd_sub, one_mul, ← mul_pow,
        ← eNorm_mul, mul_mul_mul_comm]
    simp only [h]
    rw [Measure.volume_eq_prod, lintegral_prod_mul (hm _ _ _).aemeasurable (hm _ _ _).aemeasurable]
    exact mul_le_mul' (lintegral_eNorm_gaussianPDFReal_mul_sq_le hα hs _ _)
      (lintegral_eNorm_gaussianPDFReal_mul_sq_le one_pos hs _ _)
  · -- The square root of the bound is a constant times the arcsine weight.
    have h (s : ℝ) : (A α * a s * (A 1 * a s)) ^ (1 / 2 : ℝ) = (A α * A 1) ^ (1 / 2 : ℝ) * a s := by
      rw [mul_mul_mul_comm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← sq (a s),
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    have harc := lintegral_Ioo_inv_sqrt_sub_mul_sub hz
    simp only [sub_zero] at harc
    simp only [h]
    rw [lintegral_const_mul' _ _ (by finiteness), harc]
    finiteness

/-- **The planar equation without noise.** For `β = 0` the heat flow of a finite initial measure
solves the planar equation. For `α ≤ 0` this flow is `0`. -/
theorem IsIsonormal.isPlanarWickMildSolution_coupling_zero (hW : IsIsonormal W P)
    (hb : ∀ n, MemLp (b n) ∞ (volume : Measure (ℝ × ℝ))) (α T : ℝ)
    (ς : Measure (ℝ × ℝ)) [IsFiniteMeasure ς] :
    IsPlanarWickMildSolution P W b α 0 T ς fun z _ ↦ kernelFlow (planarHeatKernel α) ς z :=
  hW.isWickMildSolution_coupling_zero_duhamelIntegral hb (measurable_planarHeatKernel α)
    (fun t _ ↦ lintegral_eNorm_planarHeatKernel_le_one α t) ENNReal.one_ne_top
    (.of_forall (memLp_two_duhamelIntegral_kernelFlow_planarHeatKernel α ς))

end Planar

/-! ### The one-dimensional equation with space-time noise -/

section SpaceTime

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {W : Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) → Ω → ℝ}
  {b : HilbertBasis ℕ ℝ (Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)))} {β T : ℝ}
  {ς ς' : Measure ℝ} {u v : ℝ × ℝ → Ω → ℝ}

/-- **The one-dimensional Wick-ordered heat equation** `∂ₜ u = ½ ∂ₓ² u + β u ξ` on the times
`(0, T]`, with initial measure `ς` and white noise `W` on space-time `ℝ × ℝ`, time first: the
integrable random field `u`, a functional of the noise, satisfies for almost every `(x, t)`

`u (x, t) = ∫ g t (x - y) dς(y) + β ∫ 1_{0 < s < t} g (t - s) (x - y) u (y, s) dW(s, y)` almost
surely,

where `g t` is the density `gaussianPDFReal 0 t.toNNReal` and the integral against `W` is the
Skorokhod integral for the orthonormal basis `b` of bounded functions. No filtration is involved.
The equation is meant for `T > 0` and a finite measure `ς`. -/
abbrev IsSpaceTimeWickMildSolution (P : Measure Ω)
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) → Ω → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)))) (β T : ℝ)
    (ς : Measure ℝ) (u : ℝ × ℝ → Ω → ℝ) : Prop :=
  IsWickMildSolution P W b ((volume : Measure ℝ).prod (volume.restrict (Ioc 0 T)))
    (duhamelIntegrand fun t x ↦ gaussianPDFReal 0 t.toNNReal x) β
    (kernelFlow (fun t x ↦ gaussianPDFReal 0 t.toNNReal x) ς) u

/-- The integrand of the one-dimensional equation satisfies the assumptions of the general
theory. -/
theorem isWickIntegrand_spaceTime
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) → Ω → ℝ) (T : ℝ) :
    IsWickIntegrand P W ((volume : Measure ℝ).prod (volume.restrict (Ioc 0 T)))
      (duhamelIntegrand fun t x ↦ gaussianPDFReal 0 t.toNNReal x) :=
  isWickIntegrand_duhamelIntegrand (Probability.measurable_uncurry_gaussianPDFReal_toNNReal 0) W

/-- Solutions of the one-dimensional equation for the same noise and basis add, together with their
initial measures. -/
theorem IsSpaceTimeWickMildSolution.add_initial [IsFiniteMeasure ς] [IsFiniteMeasure ς']
    (hW : ∀ n, Measurable (W (b n))) (hu : IsSpaceTimeWickMildSolution P W b β T ς u)
    (hv : IsSpaceTimeWickMildSolution P W b β T ς' v) :
    IsSpaceTimeWickMildSolution P W b β T (ς + ς') fun z ω ↦ u z ω + v z ω := by
  have h := IsWickMildSolution.add (isWickIntegrand_spaceTime W T) hW hu hv
  rwa [← kernelFlow_add_measure (fun z ↦ Probability.integrable_gaussianPDFReal_const_sub ς 0 _ z.1)
    fun z ↦ Probability.integrable_gaussianPDFReal_const_sub ς' 0 _ z.1] at h

/-- Multiplying a solution of the one-dimensional equation by `c ≥ 0` multiplies its initial measure
by `c`. -/
theorem IsSpaceTimeWickMildSolution.smul_initial
    (hu : IsSpaceTimeWickMildSolution P W b β T ς u) (c : ℝ≥0) :
    IsSpaceTimeWickMildSolution P W b β T (c • ς) fun z ω ↦ c * u z ω := by
  have h := IsWickMildSolution.const_mul (duhamelIntegrand_const_mul _) hu c
  rwa [← kernelFlow_smul_measure] at h

/-- **The Duhamel integrand of the heat flow on the line is square integrable** on space-time, at
every point and for every finite initial measure. With the integrability of
`TauCeti.WickOrdered.ae_integrable_duhamelIntegrand_kernelFlow` this makes it a deterministic
integrand of the Skorokhod integral. -/
theorem memLp_two_duhamelIntegrand_kernelFlow_gaussianPDFReal (ς : Measure ℝ) [IsFiniteMeasure ς]
    (z : ℝ × ℝ) :
    MemLp (duhamelIntegrand (fun t x ↦ gaussianPDFReal 0 t.toNNReal x)
      (kernelFlow (fun t x ↦ gaussianPDFReal 0 t.toNNReal x) ς) z) 2
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  rcases le_or_gt z.2 0 with hz | hz
  · simp [funext (duhamelIntegrand_def _ _ z), Ioo_eq_empty_of_le hz]
  refine memLp_two_duhamelIntegrand_kernelFlow
    (Probability.measurable_uncurry_gaussianPDFReal_toNNReal 0)
    (fun s hs w ↦ by
      simpa only [one_mul] using lintegral_eNorm_gaussianPDFReal_mul_sq_le one_pos hs z.1 w) ?_
  have harc := lintegral_Ioo_inv_sqrt_sub_mul_sub hz
  simp only [sub_zero] at harc
  rw [lintegral_const_mul' _ _ (by finiteness), harc]
  finiteness

/-- **The one-dimensional equation without noise.** For `β = 0` the heat flow of a finite initial
measure solves the one-dimensional equation. -/
theorem IsIsonormal.isSpaceTimeWickMildSolution_coupling_zero (hW : IsIsonormal W P)
    (hb : ∀ n, MemLp (b n) ∞ ((volume : Measure ℝ).prod (volume : Measure ℝ))) (T : ℝ)
    (ς : Measure ℝ) [IsFiniteMeasure ς] :
    IsSpaceTimeWickMildSolution P W b 0 T ς fun z _ ↦
      kernelFlow (fun t x ↦ gaussianPDFReal 0 t.toNNReal x) ς z :=
  hW.isWickMildSolution_coupling_zero_duhamelIntegrand hb
    (Probability.measurable_uncurry_gaussianPDFReal_toNNReal 0)
    (fun t _ ↦ Probability.lintegral_eNorm_gaussianPDFReal_le_one 0 t.toNNReal) ENNReal.one_ne_top
    (.of_forall (memLp_two_duhamelIntegrand_kernelFlow_gaussianPDFReal ς))

end SpaceTime

end TauCeti
