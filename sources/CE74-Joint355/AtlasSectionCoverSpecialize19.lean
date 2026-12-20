import AtlasSectionRealize19
import Q473Plus.Effect.SectionRefinement
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry CategoryTheory Atlas Atlas.Query MvPolynomial
set_option maxHeartbeats 3000000
theorem section_cover_specialize19 {K L Ω : Type} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω] [IsAlgClosed Ω]
    {X : Scheme.{0}} [IsIntegral X] {V : X.Opens} (aff : IsAffineOpen V)
    [Algebra L Γ(X,V)] {b c r : ℕ} (y : Fin c → L)
    (E : List (Formula K (Fin b ⊕ Fin c)))
    (u v : Fin r → Formula K (Fin b ⊕ Fin c))
    (x : Fin b → Γ(X,V)) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter y)))
    (nz : ∀ j, Query.holds id (sectionPointQuery E (u j)) (algebraMap L Ω ∘ y))
    (bezout : (∑ j, (specializeGraphParameter y (v j)).poly id *
      (specializeGraphParameter y (u j)).poly id) - 1 ∈
        Ideal.span ((fun p : Formula L (Fin b) => p.poly id) ''
          {p | p ∈ E.map (specializeGraphParameter y)})) :
    let s := fun j => chartExpression x (specializeGraphParameter y (u j))
    (⨆ j, X.basicOpen (s j)) = V ∧ ∀ j, Nonempty (X.basicOpen (s j)) := by
  classical
  let s := fun j => chartExpression x (specializeGraphParameter y (u j))
  have h : (∑ j, chartExpression x (specializeGraphParameter y (v j)) * s j) = 1 := by
    unfold relations at rel
    rw [← rel] at bezout
    have hz := RingHom.mem_ker.mp bezout
    change aeval x _ = (0 : Γ(X,V)) at hz
    simpa only [map_sub,map_sum,map_mul,map_one,expression_aeval,sub_eq_zero,s] using hz
  have span : Ideal.span (Set.range s) = ⊤ := by
    have h1 : (1 : Γ(X,V)) ∈ Ideal.span (Set.range s) := by
      rw [← h]
      exact Submodule.sum_mem _ (fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j,rfl⟩))
    apply top_unique
    intro a _
    simpa only [mul_one] using Ideal.mul_mem_left (Ideal.span (Set.range s)) a h1
  constructor
  · refine le_antisymm (iSup_le fun j => X.basicOpen_le _) ?_
    refine (aff.iSup_basicOpen_eq_self_iff.mpr span).ge.trans (iSup_le fun z => ?_)
    obtain ⟨j,hj⟩ := z.property
    rw [← hj]
    exact le_iSup (fun j => X.basicOpen (s j)) j
  intro j
  obtain ⟨w,hw⟩ := sectionPointEval y E (u j) x full rel (nz j)
  by_contra he
  have hz : s j = 0 := eq_zero_of_basicOpen_eq_bot (s j) (bot_unique fun p hp => (he ⟨⟨p,hp⟩⟩).elim)
  exact hw ((congrArg w hz).trans (map_zero w))
#print axioms section_cover_specialize19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

