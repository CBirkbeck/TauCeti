/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Polarization

/-!
# Character twists of conjugate self-dual pairings

A character conjugate to its inverse preserves the polarizations of a representation.
For a lift `c` whose square lies in the subgroup, twisting multiplies the sign of the
pairing by the character evaluated at `c²`. This is the character factor in the sign
rule for unitary group parameters.
-/

public section

namespace Representation

open LinearMap (BilinForm)
open TauCeti (companionCharacter)

variable {A H V : Type*} [CommSemiring A] [Group H] {G : Subgroup H} [G.Normal]
  [AddCommMonoid V] [Module A V] {ρ : Representation A G V} {c : H} {χ : G →* Aˣ}

/-- Twisting by a character equal to its companion for the trivial multiplier preserves
the same bilinear form and multiplier. -/
theorem isPolarization_charTwist_iff (hχ : companionCharacter c 1 χ = χ)
    {ψ : H →* Aˣ} {B : BilinForm A V} :
    IsPolarization (charTwist χ ρ) c ψ B ↔ IsPolarization ρ c ψ B := by
  rw [isPolarization_iff, isPolarization_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun g ↦
    forall_congr' fun u ↦ forall_congr' fun v ↦ ?_
  have e : χ (MulAut.conjNormal c g⁻¹) = χ g := by
    simpa using DFunLike.congr_fun hχ g
  rw [charTwist_apply_apply, charTwist_apply_apply, map_smul, LinearMap.smul_apply,
    map_smul, smul_eq_mul, smul_eq_mul, e, mul_left_comm (ψ g : A), Units.mul_right_inj]

/-- The twist changes sign by `χ(c²)`. Conjugation fixes the square, so this factor
squares to one even when the lift is not an involution. -/
theorem charTwist_polarization_sign_iff (hχ : companionCharacter c 1 χ = χ)
    (hc : c * c ∈ G) {ψ : H →* Aˣ} {b : A} {B : BilinForm A V} :
    (IsPolarization (charTwist χ ρ) c ψ B ∧
      ∀ u v, B v u = b * (χ ⟨c * c, hc⟩ : A) * B u (charTwist χ ρ ⟨c * c, hc⟩ v)) ↔
    (IsPolarization ρ c ψ B ∧ ∀ u v, B v u = b * B u (ρ ⟨c * c, hc⟩ v)) := by
  let s : G := ⟨c * c, hc⟩
  have e : MulAut.conjNormal c s = s := by
    apply Subtype.ext
    change c * (c * c) * c⁻¹ = c * c
    simp [mul_assoc]
  have hs := (TauCeti.companionCharacter_eq_iff c 1 χ).mp hχ s
  rw [e, one_apply] at hs
  rw [isPolarization_charTwist_iff hχ]
  refine and_congr_right fun _ ↦ forall_congr' fun u ↦ forall_congr' fun v ↦ ?_
  rw [charTwist_apply_apply, map_smul, smul_eq_mul, mul_assoc, ← mul_assoc (χ s : A),
    ← Units.val_mul, hs, Units.val_one, one_mul]

end Representation
