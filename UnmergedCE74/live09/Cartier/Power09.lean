import Power06
import ChartQuotient

namespace Cartier473

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

theorem power09_base_change (f : R →+* S) (K J : Ideal R) (h : R) (n : ℕ)
    (eqn : K ^ n ⊔ J = Ideal.span {h} ⊔ J) :
    (Ideal.map f K) ^ n ⊔ Ideal.map f J =
      Ideal.span {f h} ⊔ Ideal.map f J := by
  simpa only [Ideal.map_sup, Ideal.map_pow, Ideal.map_span, Set.image_singleton]
    using congrArg (Ideal.map f) eqn

theorem power09_sections {ι : Type*} (f : R →+* S) (g : ι → R) :
    Ideal.map f (Ideal.span (Set.range g)) =
      Ideal.span (Set.range (fun j => f (g j))) := by
  rw [Ideal.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨g j, ⟨j, rfl⟩, rfl⟩

/-- Apply the dehomogenization map to the homogeneous generators. -/
theorem power09_dehom {ι : Type*} (d : R →+* S) (g : ι → R)
    (J : Ideal R) (h : R) (n : ℕ)
    (eqn : Ideal.span (Set.range g) ^ n ⊔ J = Ideal.span {h} ⊔ J) :
    Ideal.span (Set.range (fun j => d (g j))) ^ n ⊔ Ideal.map d J =
      Ideal.span {d h} ⊔ Ideal.map d J := by
  rw [← power09_sections d g]
  exact power09_base_change d _ J h n eqn

theorem power09_restrict {ι : Type*} (d : R →+* S) (q : S →+* T)
    (g : ι → R) (J : Ideal R) (h : R) (n : ℕ)
    (eqn : Ideal.span (Set.range g) ^ n ⊔ J = Ideal.span {h} ⊔ J)
    (kill : Ideal.map d J ≤ RingHom.ker q) :
    Ideal.span (Set.range (fun j => q (d (g j)))) ^ n =
      Ideal.span {q (d h)} := by
  have e := chart_power_of_ambient_sup q (Ideal.map d J)
    (Ideal.span (Set.range (fun j => d (g j)))) (Ideal.span {d h}) n kill
    (power09_dehom d g J h n eqn)
  rw [power09_sections, Ideal.map_span, Set.image_singleton] at e
  exact e

end Cartier473
