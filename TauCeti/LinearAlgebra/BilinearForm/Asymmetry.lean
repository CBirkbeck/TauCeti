/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Determinant of the asymmetry of a bilinear form

In the conjugate self-duality condition for unitary parameters, transposing the pairing
amounts to acting on the second argument by the square of a lift, scaled by a sign.
The Gram determinant constrains this action even without the invariance condition.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [Fintype ι] [DecidableEq ι] (e : Module.Basis ι R V) {B : BilinForm R V} {f : V →ₗ[R] V}

/-- When the transposed pairing acts by a scalar times an endomorphism on the second
argument, the resulting determinant factor fixes the Gram determinant. This identity
also holds for degenerate pairings. -/
theorem det_toMatrix_mul_pow_mul_det_of_flip {b : R}
    (h : ∀ u v, B v u = b * B u (f v)) :
    (toMatrix e B).det * (b ^ Fintype.card ι * f.det) = (toMatrix e B).det := by
  have hf : B.flip = b • B.compRight f := by
    ext u v
    exact h u v
  have hd : (toMatrix e B.flip).det = (toMatrix e B).det :=
    LinearMap.det_toMatrix₂_flip e B
  rw [hf, map_smul, toMatrix_compRight, Matrix.det_smul, Matrix.det_mul,
    LinearMap.det_toMatrix, mul_left_comm] at hd
  exact hd

/-- For the unitary group sign `(-1)^(N-1)`, the square of the lift acts with
determinant one in every rank `N` when the Gram determinant is cancellable.
Over a domain this last condition is just nondegeneracy. -/
theorem det_eq_one_of_unitary_sign (hB : IsLeftRegular (toMatrix e B).det)
    (h : ∀ u v, B v u = (-1 : R) ^ (Fintype.card ι - 1) * B u (f v)) :
    f.det = 1 := by
  have hd := det_toMatrix_mul_pow_mul_det_of_flip e h
  rw [← pow_mul, Nat.mul_comm, (Nat.even_mul_pred_self _).neg_one_pow, one_mul] at hd
  exact hB (hd.trans (mul_one _).symm)

end LinearMap.BilinForm
