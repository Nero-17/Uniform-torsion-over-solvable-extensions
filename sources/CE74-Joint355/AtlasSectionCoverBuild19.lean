import AtlasSectionCoverQuery19
import AtlasSectionPointBack
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry CategoryTheory Atlas Atlas.Query MvPolynomial
theorem sectionCoverQuery19_build {K L Ω : Type} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω] [IsAlgClosed Ω]
    {b c r : ℕ} {X : Scheme.{0}} {V : X.Opens}
    [Algebra L Γ(X,V)] [IsDomain Γ(X,V)] [Algebra.FiniteType L Γ(X,V)]
    (y : Fin c → L) (E : List (Formula K (Fin b ⊕ Fin c)))
    (u v : Fin r → Formula K (Fin b ⊕ Fin c))
    (x : Fin b → Γ(X,V)) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter y)))
    (nz : ∀ j, Nonempty (X.basicOpen (chartExpression x (specializeGraphParameter y (u j)))))
    (bezout : (∑ j, (specializeGraphParameter y (v j)).poly id *
      (specializeGraphParameter y (u j)).poly id) - 1 ∈
        Ideal.span ((fun p : Formula L (Fin b) => p.poly id) ''
          {p | p ∈ E.map (specializeGraphParameter y)})) :
    Query.holds id (sectionCoverQuery19 E u v) (algebraMap L Ω ∘ y) := by
  apply (sectionCoverQuery19_spec y E u v).mpr
  constructor
  · intro j
    refine sectionPointBack y E (u j) x full rel _ rfl ?_
    intro hz
    obtain ⟨p,hp⟩ := Classical.choice (nz j)
    rw [hz] at hp
    simpa using hp
  intro z hz
  obtain ⟨φ,hφ⟩ := (patch_points x full _ rel z).mp hz
  unfold relations at rel
  rw [← rel] at bezout
  have h := RingHom.mem_ker.mp bezout
  change aeval x _ = (0 : Γ(X,V)) at h
  have ev := congrArg φ h
  have hfun : (fun i => φ (x i)) = z := funext hφ
  simpa only [map_sub,map_sum,map_mul,map_one,map_zero,expression_aeval,expression_map,
    hfun,sub_eq_zero] using ev
#print axioms sectionCoverQuery19_build
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
