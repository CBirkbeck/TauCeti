/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Polarization

/-!
# Change of representative for conjugate self-duality

For a normal subgroup of index two, the sign in the unitary group parameter dictionary
(Gan–Gross–Prasad, §3) involves the square of a lift of the nontrivial coset. Changing
the lift transports the pairing in its second variable. This works in any coset whose
square is trivial in the quotient, without semisimplicity or a dimension restriction.
-/

public section

namespace Representation

open LinearMap (BilinForm)

variable {A H V : Type*} [CommSemiring A] [Group H] {G : Subgroup H} [G.Normal]
  [AddCommMonoid V] [Module A V] {ρ : Representation A G V} {c d : H}

/-- Transport a polarization from `c` to `d` in the same coset by acting on the second
argument by `c * d⁻¹`. The multiplier character is unchanged. -/
theorem IsPolarization.changeRepresentative {ψ : H →* Aˣ} {B : BilinForm A V}
    (h : IsPolarization ρ c ψ B) (hcd : c * d⁻¹ ∈ G) :
    IsPolarization ρ d ψ (B.compRight (ρ ⟨c * d⁻¹, hcd⟩)) := by
  let k : G := ⟨c * d⁻¹, hcd⟩
  refine ⟨⟨fun u hu ↦ h.nondegenerate.1 u ?_, fun v hv ↦ ?_⟩, fun g u v ↦ ?_⟩
  · intro v
    obtain ⟨w, rfl⟩ := (ρ.apply_bijective k).surjective v
    exact hu w
  · exact (ρ.apply_bijective k).injective ((h.nondegenerate.2 (ρ k v) hv).trans
      (map_zero (ρ k)).symm)
  · have e : MulAut.conjNormal c g⁻¹ * k = k * MulAut.conjNormal d g⁻¹ := by
      apply Subtype.ext
      change c * _ * c⁻¹ * (c * d⁻¹) = c * d⁻¹ * (d * _ * d⁻¹)
      simp [mul_assoc]
    change B (ρ g u) (ρ k v) = _ * B u (ρ k (ρ _ v))
    rw [h.apply_left, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, e]

/-- Conjugate self-duality with sign `b` relative to `c`. For the usual signs take
`b = ±1`. The square correction allows lifts that are not involutions. -/
def IsConjugateSelfDual (ρ : Representation A G V) (c : H) (hc : c * c ∈ G) (b : A) : Prop :=
  ∃ B : BilinForm A V, IsPolarization ρ c 1 B ∧
    ∀ u v, B v u = b * B u (ρ ⟨c * c, hc⟩ v)

/-- The same sign works for any other representative of the coset. -/
theorem IsConjugateSelfDual.changeRepresentative {hc : c * c ∈ G} {b : A}
    (h : IsConjugateSelfDual ρ c hc b) (hcd : c * d⁻¹ ∈ G) (hd : d * d ∈ G) :
    IsConjugateSelfDual ρ d hd b := by
  obtain ⟨B, hB, hs⟩ := h
  refine ⟨_, hB.changeRepresentative hcd, fun u v ↦ ?_⟩
  let k : G := ⟨c * d⁻¹, hcd⟩
  have e : MulAut.conjNormal c k⁻¹ * ⟨c * c, hc⟩ = k * ⟨d * d, hd⟩ := by
    apply Subtype.ext
    change c * (c * d⁻¹)⁻¹ * c⁻¹ * (c * c) = c * d⁻¹ * (d * d)
    simp [mul_assoc]
  change B v (ρ k u) = b * B u (ρ k (ρ _ v))
  rw [hs, hB.apply_left, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, e]
  simp

/-- Conjugate self-duality of a given sign depends only on the coset of the lift. -/
theorem isConjugateSelfDual_iff_of_mul_inv_mem {hc : c * c ∈ G} {hd : d * d ∈ G} {b : A}
    (hcd : c * d⁻¹ ∈ G) :
    IsConjugateSelfDual ρ c hc b ↔ IsConjugateSelfDual ρ d hd b :=
  ⟨fun h ↦ h.changeRepresentative hcd hd,
    fun h ↦ h.changeRepresentative (by simpa using G.inv_mem hcd) hc⟩

end Representation
