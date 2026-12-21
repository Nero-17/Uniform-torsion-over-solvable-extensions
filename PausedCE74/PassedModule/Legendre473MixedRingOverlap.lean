import Legendre473MixedOutputAtPrime

noncomputable section
namespace Q473.Legendre473.MixedOrigin
open CategoryTheory AlgebraicGeometry

theorem mixedRingOverlap473 {R : Type} [CommRing R] [Algebra ℚ R]
    (a b u v t s : R) (ht : (1-a*u)*t = 1) (hs : (1-a*u)*s = 1)
    (p q : Chart false →ₐ[ℚ] R)
    (hp : p (x false) = mixedX a b u v t)
    (hp' : p (y false) = mixedY a b u v t)
    (hq : q (x false) = mixedX a b u v s)
    (hq' : q (y false) = mixedY a b u v s) :
    p = q ∧ ∀ (X : Scheme.{0}) (j : X ⟶ Spec (.of R)),
      j ≫ Spec.map (CommRingCat.ofHom p.toRingHom) ≫ legendreInl =
      j ≫ Spec.map (CommRingCat.ofHom q.toRingHom) ≫ legendreInl := by
  have e : t = s := by
    calc
      t = t*((1-a*u)*s) := by rw [hs, mul_one]
      _ = ((1-a*u)*t)*s := by rw [← mul_assoc, mul_comm t (1-a*u)]
      _ = s := by rw [ht, one_mul]
  subst s
  have he : p = q := by
    apply chart_ext
    · exact hp.trans hq.symm
    · exact hp'.trans hq'.symm
  exact ⟨he, fun X j => by rw [he]⟩

end Q473.Legendre473.MixedOrigin
