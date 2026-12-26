/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Geometry.Symplectic.Complex.Line
public import TauCeti.Geometry.Symplectic.Liouville.Radial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Contact velocity of a rotating line

The radial Liouville form on the complex plane restricts to half the angular form on the
unit circle. A time-dependent rotation adds half its angular velocity to the contact velocity
of a moving point on that circle. In particular both ends of the imaginary axis have the
same contact velocity under rotation, even though their ambient velocities are opposite.
-/

public section

open Complex

namespace TauCeti

variable {θ : ℝ → ℝ} {t a : ℝ}

/-- Rotating a plane curve by a time-dependent angle changes its radial Liouville velocity
by half the angular speed times the squared distance to the origin. -/
theorem radialPrimitive_apply_deriv_circleMap_mul (hθ : HasDerivAt θ a t)
    {z : ℝ → ℂ} (hz : DifferentiableAt ℝ z t) :
    stdComplexSymplecticForm.radialPrimitive.val (circleMap 0 1 (θ t) * z t)
      ![deriv (F := ℂ) (fun s ↦ circleMap 0 1 (θ s) * z s) t] =
    stdComplexSymplecticForm.radialPrimitive.val (z t) ![deriv (F := ℂ) z t] +
      a * ‖z t‖ ^ 2 / 2 := by
  let u := circleMap 0 1 (θ t)
  have hu : ‖u‖ = 1 := by simp [u, norm_circleMap_zero]
  have hd : HasDerivAt (fun s ↦ circleMap 0 1 (θ s) * z s)
      (u * deriv z t + z t * (a • (u * I))) t := by
    rw [add_comm, mul_comm (z t)]
    exact HasDerivAt.mul (HasDerivAt.scomp t (hasDerivAt_circleMap 0 1 (θ t)) hθ) hz.hasDerivAt
  erw [hd.deriv, SymplecticForm.radialPrimitive_apply, SymplecticForm.radialPrimitive_apply,
    show z t * (a • (u * I)) = u * (a • (I * z t)) by
      rw [mul_smul_comm, mul_smul_comm]
      congr 1
      ring,
    ← mul_add, stdComplexSymplecticForm_mul_mul, hu]
  simp only [stdComplexSymplecticForm_apply, Complex.real_smul, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- On the ideal boundary of the complex plane, both ends of any line through zero move
positively for positive angular speed and negatively for negative angular speed. This applies
to the two ends of the imaginary axis by taking the initial point to be either `I` or `-I`. -/
theorem radialPrimitive_apply_deriv_circleMap_mul_const (hθ : HasDerivAt θ a t)
    {z : ℂ} (hz : ‖z‖ = 1) :
    stdComplexSymplecticForm.radialPrimitive.val (circleMap 0 1 (θ t) * z)
      ![deriv (F := ℂ) (fun s ↦ circleMap 0 1 (θ s) * z) t] = a / 2 := by
  erw [radialPrimitive_apply_deriv_circleMap_mul hθ (differentiableAt_const z),
    SymplecticForm.radialPrimitive_apply, deriv_const, hz]
  simp

end TauCeti
