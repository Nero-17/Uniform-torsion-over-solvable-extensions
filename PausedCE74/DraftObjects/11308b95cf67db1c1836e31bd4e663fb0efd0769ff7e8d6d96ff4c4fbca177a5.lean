import Cartier473Hyperplane

open AlgebraicGeometry

namespace Cartier473

theorem power06 {R S : Type*} [CommRing R] [CommRing S]
    (q : R →+* S) (surj : Function.Surjective q) (K : Ideal R) (h : R) (n : ℕ) :
    (Ideal.map q K) ^ n = Ideal.span {q h} ↔
      K ^ n ⊔ RingHom.ker q = Ideal.span {h} ⊔ RingHom.ker q := by
  have eq : Ideal.span {q h} = Ideal.map q (Ideal.span {h}) := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [← Ideal.map_pow, eq, ← (Ideal.comap_injective_of_surjective q surj).eq_iff,
    Ideal.comap_map_of_surjective' q surj, Ideal.comap_map_of_surjective' q surj]

set_option backward.isDefEq.respectTransparency false in
theorem sheaf_power06 {X : Scheme.{0}} (I : X.IdealSheafData)
    (U : X.affineOpens) {R : Type*} [CommRing R] (q : R →+* Γ(X, U.1))
    (surj : Function.Surjective q) (K : Ideal R) (h : R) (n : ℕ)
    (image : I.ideal U = Ideal.map q K) :
    (I ^ n).ideal U = Ideal.span {q h} ↔
      K ^ n ⊔ RingHom.ker q = Ideal.span {h} ⊔ RingHom.ker q := by
  change (I.ideal U) ^ n = Ideal.span {q h} ↔ _
  rw [image]
  exact power06 q surj K h n

end Cartier473
