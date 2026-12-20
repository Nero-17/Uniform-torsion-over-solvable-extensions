import AtlasSectionCoverPoints19
import AtlasJacobianParam
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry CategoryTheory Atlas Atlas.Query MvPolynomial
variable {K L Ω : Type} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω] [IsAlgClosed Ω]
    {b c r : ℕ}
def sectionCoverQuery19 (E : List (Formula K (Fin b ⊕ Fin c)))
    (u v : Fin r → Formula K (Fin b ⊕ Fin c)) : Query K (Fin c) :=
  .both (overlapConj 1 (fun j => sectionPointQuery E (u j)))
    (.all b (.imp (vanishes E) (vanishes [.sub (jacSum fun j => .mul (v j) (u j)) (.coeff 1)])))
theorem sectionCoverQuery19_spec (y : Fin c → L)
    (E : List (Formula K (Fin b ⊕ Fin c)))
    (u v : Fin r → Formula K (Fin b ⊕ Fin c)) :
    Query.holds id (sectionCoverQuery19 E u v) (algebraMap L Ω ∘ y) ↔
    (∀ j, Query.holds id (sectionPointQuery E (u j)) (algebraMap L Ω ∘ y)) ∧
    ∀ z : Fin b → Ω, (∀ p ∈ E.map (specializeGraphParameter y), chartExpression z p = 0) →
      ∑ j, chartExpression z (specializeGraphParameter y (v j)) *
        chartExpression z (specializeGraphParameter y (u j)) = 1 := by
  rw [sectionCoverQuery19,Query.holds,overlapConj_base,Query.holds]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro z
  rw [Query.holds,vanishes_spec,vanishes_spec]
  have h (f : Fin r → Formula K (Fin b ⊕ Fin c)) :
      chartExpression z (specializeGraphParameter y (jacSum f)) =
      ∑ j, chartExpression z (specializeGraphParameter y (f j)) := by
    have aux (ps : List (Formula K (Fin b ⊕ Fin c))) :
        chartExpression z (specializeGraphParameter y (ps.foldr Formula.add (.coeff 0))) =
        (ps.map (fun p => chartExpression z (specializeGraphParameter y p))).sum := by
      induction ps <;> simp_all [specializeGraphParameter, chartExpression]
    rw [jacSum,aux,List.map_ofFn,List.sum_ofFn]
    rfl
  simp only [List.map_singleton,List.mem_singleton,forall_eq,specializeGraphParameter,
    chartExpression,h,map_one,sub_eq_zero]
theorem sectionCoverQuery19_realize
    {X : Scheme.{0}} [IsIntegral X] {V : X.Opens} (aff : IsAffineOpen V)
    [Algebra L Γ(X,V)] [IsDomain Γ(X,V)] [Algebra.FiniteType L Γ(X,V)]
    (y : Fin c → L) (E : List (Formula K (Fin b ⊕ Fin c)))
    (u v : Fin r → Formula K (Fin b ⊕ Fin c))
    (x : Fin b → Γ(X,V)) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter y)))
    (pass : Query.holds id (sectionCoverQuery19 E u v) (algebraMap L Ω ∘ y)) :
    let s := fun j => chartExpression x (specializeGraphParameter y (u j))
    (⨆ j, X.basicOpen (s j)) = V ∧ ∀ j, Nonempty (X.basicOpen (s j)) := by
  obtain ⟨nz,check⟩ := (sectionCoverQuery19_spec y E u v).mp pass
  exact cover_by_point_tests19 aff y E u v x full rel nz check
#print axioms sectionCoverQuery19_realize
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

