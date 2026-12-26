/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Topology.Spectral.Visibility

/-!
# Visibility on affine spectra

Finitely many equations witness visibility when their common zero locus is the point closure.
For weak visibility it suffices that the point be generic in one irreducible component of that
zero locus. The two tests below express this distinction using radicals and minimal primes.
-/

public section

open TauCeti Set Topology TopologicalSpace

namespace PrimeSpectrum

variable {R : Type*} [CommSemiring R] (p : PrimeSpectrum R)

/-- A point is visible exactly when its prime ideal is the radical of a finitely generated
ideal. -/
theorem isOpen_closure_singleton_inverseTopology_iff_exists_fg_radical :
    IsOpen[inverseTopology (PrimeSpectrum R)] (closure {p}) ↔
      ∃ I : Ideal R, I.FG ∧ I.radical = p.asIdeal := by
  rw [isOpen_closure_singleton_inverseTopology_iff, closure_singleton]
  constructor
  · intro hc
    obtain ⟨I, hI, he⟩ := isCompact_isOpen_iff_ideal.mp
      ⟨hc, (isClosed_zeroLocus _).isOpen_compl⟩
    refine ⟨I, hI, ?_⟩
    rw [← vanishingIdeal_zeroLocus_eq_radical, compl_injective he,
      vanishingIdeal_zeroLocus_eq_radical, p.isPrime.radical]
  · rintro ⟨I, hI, he⟩
    exact (isCompact_isOpen_iff_ideal.mpr
      ⟨I, hI, by rw [← he, zeroLocus_radical]⟩).1

/-- A point is weakly visible exactly when its prime ideal is minimal over some finitely
generated ideal. -/
theorem isLocallyClosed_singleton_inverseTopology_iff_exists_fg_isMinimalPrime :
    @IsLocallyClosed (PrimeSpectrum R) (inverseTopology (PrimeSpectrum R)) {p} ↔
      ∃ I : Ideal R, I.FG ∧ I.IsMinimalPrime p.asIdeal := by
  rw [isLocallyClosed_singleton_inverseTopology_iff]
  constructor
  · rintro ⟨U, ho, hc, hp, hgen⟩
    obtain ⟨I, hI, rfl⟩ := isCompact_isOpen_iff_ideal.mp ⟨hc, ho⟩
    refine ⟨I, hI, ⟨p.isPrime, not_not.mp hp⟩, ?_⟩
    rintro J ⟨hJ, hIJ⟩ hJp
    have he : (⟨J, hJ⟩ : PrimeSpectrum R) = p := by
      by_contra hne
      exact hgen _ ((le_iff_specializes _ _).mp hJp) hne hIJ
    exact le_of_eq (congrArg asIdeal he.symm)
  · rintro ⟨I, hI, hp⟩
    obtain ⟨hc, ho⟩ := isCompact_isOpen_iff_ideal.mpr ⟨I, hI, rfl⟩
    refine ⟨_, ho, hc, fun h ↦ h hp.le, ?_⟩
    intro q hq hne hIq
    have hqp := (le_iff_specializes _ _).mpr hq
    exact hne (le_antisymm hqp (hp.2 ⟨q.isPrime, hIq⟩ hqp))

end PrimeSpectrum
