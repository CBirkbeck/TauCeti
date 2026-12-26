/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Field.IsField
public import TauCeti.CategoryTheory.Monoidal.TensorZeroDivisor
import Mathlib.RingTheory.Ideal.Quotient.Basic
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Tensor zero-divisors among module maps

Over a field, a pair of nonzero maps is detected on a single pure tensor. Conversely,
multiplication by a nonzero nonunit tensors to zero with the quotient map by its image.
-/

public section

open CategoryTheory CategoryTheory.MonoidalCategory ModuleCat
open scoped TensorProduct

namespace TauCeti

universe u

/-- Two nonzero maps of vector spaces have nonzero tensor product, with no dimension bound. -/
theorem noTensorZeroDivisorsHom_moduleCat (K : Type u) [Field K] :
    NoTensorZeroDivisorsHom (ModuleCat.{u} K) := by
  rw [noTensorZeroDivisorsHom_iff]
  intro X Y Z W f g h
  by_cases hf : ∀ x, f x = 0
  · exact Or.inl (ModuleCat.hom_ext (LinearMap.ext hf))
  push Not at hf
  obtain ⟨x, hx⟩ := hf
  refine Or.inr (ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_))
  change g z = 0
  by_contra hz
  apply tmul_ne_zero (R := K) hx hz
  rw [← ModuleCat.MonoidalCategory.tensorHom_tmul, h]
  rfl

/-- A nontrivial commutative ring is a field precisely when its module category has
no tensor zero-divisors on morphisms. -/
theorem noTensorZeroDivisorsHom_moduleCat_iff (R : Type u) [CommRing R] [Nontrivial R] :
    NoTensorZeroDivisorsHom (ModuleCat.{u} R) ↔ IsField R := by
  constructor
  · intro h
    refine ⟨exists_pair_ne R, mul_comm, fun {r} hr ↦ ?_⟩
    let I := Ideal.span ({r} : Set R)
    let f := ModuleCat.ofHom (r • (LinearMap.id : R →ₗ[R] R))
    let g := ModuleCat.ofHom I.mkQ
    have hf : f ≠ 0 := by
      intro e
      have he : r * 1 = 0 := congrArg (fun k ↦ k.hom (1 : R)) e
      exact hr (by simpa using he)
    have ht : f ⊗ₘ g = 0 := by
      apply ModuleCat.MonoidalCategory.tensor_ext
      intro x y
      change (r • x) ⊗ₜ[R] I.mkQ y = 0
      rw [TensorProduct.smul_tmul, ← map_smul]
      have hy : I.mkQ (r • y) = 0 :=
        (Submodule.Quotient.mk_eq_zero I).mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right r y))
      rw [hy, TensorProduct.tmul_zero]
    have hg := (noTensorZeroDivisorsHom_iff.mp h f g ht).resolve_left hf
    have he : I.mkQ 1 = 0 := congrArg (fun k ↦ k.hom (1 : R)) hg
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero I).mp he)
    exact ⟨b, hb.symm⟩
  · intro h
    let := h.toField
    exact noTensorZeroDivisorsHom_moduleCat R

end TauCeti
