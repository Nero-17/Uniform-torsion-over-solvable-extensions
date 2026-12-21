import Kummer473RepeatedMarks83

namespace Q473.Kummer473
open AlgebraicGeometry Finset
open scoped Classical

theorem markedResidueDegree83 {K : Type} [Field K] (C : Scheme.{0})
    [∀ x : C, Algebra K (C.residueField x)] {n b : ℕ} (p : Fin n → C)
    (degree : ∀ i, Module.finrank K (C.residueField (p i)) ≤ b) :
    (∑ x ∈ univ.image p, (univ.filter fun i => p i = x).card *
      Module.finrank K (C.residueField x)) ≤ n*b := by
  rw [← markedDegreeSum83 p (fun x => Module.finrank K (C.residueField x))]
  calc
    _ ≤ ∑ _i : Fin n, b := Finset.sum_le_sum fun i _ => degree i
    _ = _ := by simp

theorem affineMarkedIdeal83 {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) {n : ℕ} (p : Fin n → PrimeSpectrum R) :
    ∏ i, Ideal.map f (p i).asIdeal =
      ∏ x ∈ univ.image p, (Ideal.map f x.asIdeal) ^
        (univ.filter fun i => p i = x).card :=
  markedIdealProduct83 (fun x : PrimeSpectrum R => Ideal.map f x.asIdeal) p

end Q473.Kummer473
