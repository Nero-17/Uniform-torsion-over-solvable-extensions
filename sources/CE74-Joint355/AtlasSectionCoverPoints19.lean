import AtlasSectionCoverSpecialize19
import AtlasSectionReverse
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry CategoryTheory Atlas Atlas.Query MvPolynomial
set_option maxHeartbeats 3000000
theorem cover_by_point_tests19 {K L Ω : Type} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω] [IsAlgClosed Ω]
    {X : Scheme.{0}} [IsIntegral X] {V : X.Opens} (aff : IsAffineOpen V)
    [Algebra L Γ(X,V)] [IsDomain Γ(X,V)] [Algebra.FiniteType L Γ(X,V)]
    {b c r : ℕ} (y : Fin c → L)
    (E : List (Formula K (Fin b ⊕ Fin c)))
    (u v : Fin r → Formula K (Fin b ⊕ Fin c))
    (x : Fin b → Γ(X,V)) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter y)))
    (nz : ∀ j, Query.holds id (sectionPointQuery E (u j)) (algebraMap L Ω ∘ y))
    (check : ∀ z : Fin b → Ω, (∀ p ∈ E.map (specializeGraphParameter y), chartExpression z p = 0) →
      ∑ j, chartExpression z (specializeGraphParameter y (v j)) *
        chartExpression z (specializeGraphParameter y (u j)) = 1) :
    let s := fun j => chartExpression x (specializeGraphParameter y (u j))
    (⨆ j, X.basicOpen (s j)) = V ∧ ∀ j, Nonempty (X.basicOpen (s j)) := by
  refine section_cover_specialize19 aff y E u v x full rel nz ?_
  have h : ∑ j, chartExpression x (specializeGraphParameter y (v j)) *
      chartExpression x (specializeGraphParameter y (u j)) = 1 := by
    by_contra he
    obtain ⟨φ,hφ⟩ := section_geometric_value L Ω Γ(X,V) _ (sub_ne_zero.mpr he)
    have hp := check (fun i => φ (x i)) ((patch_points x full _ rel _).mpr ⟨φ,fun _ => rfl⟩)
    apply hφ
    rw [map_sub,map_one,sub_eq_zero,map_sum]
    simpa only [map_mul,expression_map] using hp
  unfold relations at rel
  rw [← rel]
  apply RingHom.mem_ker.mpr
  change aeval x _ = (0 : Γ(X,V))
  simp only [map_sub,map_sum,map_mul,map_one,expression_aeval,h,sub_self]
#print axioms cover_by_point_tests19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
