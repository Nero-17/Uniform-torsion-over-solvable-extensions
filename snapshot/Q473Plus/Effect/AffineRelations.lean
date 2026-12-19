import Q473Plus.Effect.CanonicalException
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry MvPolynomial
noncomputable section
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] {n : ℕ}

theorem map_relations (f : R →ₐ[K] S) (inj : Function.Injective f)
    (x : Fin n → R) (E : List (Atlas.Formula K (Fin n))) :
    relations (f ∘ x) E ↔ relations x E := by
  have e : f.comp (aeval x) = aeval (R := K) (f ∘ x) := by ext i; simp
  have eq : RingHom.ker (aeval (R := K) (f ∘ x)).toRingHom =
      RingHom.ker (aeval (R := K) x).toRingHom := by
    rw [← e]
    ext a
    change f (aeval x a) = 0 ↔ aeval x a = 0
    rw [← map_zero f,inj.eq_iff]
  unfold relations
  rw [eq]

variable {X : Scheme.{0}} [IsIntegral X] {I : Type}
    (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)

theorem affine_relations (e : Fin n ≃ I) (i : live g) (E : List (Atlas.Formula K (Fin n))) :
    letI := baseField π
    letI := (baseRing π (projectiveOpen g i)).toAlgebra
    relations (fun j => genericRatios g i (e j)) E ↔
      relations (fun j => allRatio g (e j) i) E := by
  letI := baseField π
  letI := (baseRing π (projectiveOpen g i)).toAlgebra
  letI : Nonempty (projectiveOpen g i) := i.property
  exact map_relations (chartEmbedding π (projectiveOpen g i))
    (germ_injective_of_isIntegral X (genericPoint X) (live_point g i))
    (fun j => allRatio g (e j) i) E
end
end Q473Plus.Effect.Payload
