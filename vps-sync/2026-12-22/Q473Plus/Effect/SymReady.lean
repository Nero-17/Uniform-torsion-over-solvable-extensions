import Q473Plus.Effect.FixedSymmetry
import Q473Plus.Effect.DivisorTest

theorem q473_symmetry_map_iff {A ι : Type*} [CommRing A]
    (f : A →+* A) (g : ι → A) (J : Ideal A)
    (h : Ideal.span (Set.range g) = J) :
    Ideal.span (Set.range fun i => f (g i)) = J ↔ Ideal.map f J = J := by
  subst J
  rw [Ideal.map_span, ← Set.range_comp]
  rfl

theorem q473_symmetry_descends {R S : Type*} [CommRing R] [CommRing S]
    (π : R →+* S) (f : R →+* R) (φ : S →+* S) (J : Ideal R)
    (h : φ.comp π = π.comp f) (eq : Ideal.map f J = J) :
    Ideal.map φ (Ideal.map π J) = Ideal.map π J := by
  rw [Ideal.map_map, h, ← Ideal.map_map, eq]

