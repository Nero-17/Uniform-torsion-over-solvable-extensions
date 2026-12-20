import AtlasSectionPrincipalBezout19
import AtlasSectionExpress19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas MvPolynomial
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 4200
theorem principal_formulas19 {L : Type} [Field L] {b : ℕ}
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of L))
    (g : X ⟶ projective (Fin b)) [IsClosedImmersion (prod.lift π g)]
    (D : X.Modules) (can : fixedCanonical π D)
    (E : Fin b → List (Formula L (Fin b)))
    (patch : allPatchRelations π g (Equiv.refl _) E) :
    letI : ∀ i : live g, Algebra L Γ(X,projectiveOpen g i) :=
      fun i => (baseRing π (projectiveOpen g i)).toAlgebra
    ∃ (n : live g → ℕ) (u v : ∀ i, Fin (n i) → Formula L (Fin b)),
      let s := fun i j => chartExpression (fun k => allRatio g k i) (u i j)
      (∀ i, (⨆ j, X.basicOpen (s i j)) = projectiveOpen g i) ∧
      (∀ i j, Nonempty (X.basicOpen (s i j))) ∧
      (∀ i j, Nonempty (SheafOfModules.over D (X.basicOpen (s i j)) ≅ SheafOfModules.unit _)) ∧
      ∀ i, (∑ j, (v i j).poly id * (u i j).poly id) - 1 ∈
        Ideal.span ((fun p : Formula L (Fin b) => p.poly id) '' {p | p ∈ E i.val}) := by
  classical
  letI : ∀ i : live g, Algebra L Γ(X,projectiveOpen g i) :=
    fun i => (baseRing π (projectiveOpen g i)).toAlgebra
  obtain ⟨n,s,cover,_,_,ne,triv,_⟩ := canonical_principal19 π g D can
  obtain ⟨a,ha⟩ := canonical_principal_bezout19 π g n s cover
  choose u hu using fun i j => sectionExpress19 π g i (s i j)
  choose v hv using fun i j => sectionExpress19 π g i (a i j)
  refine ⟨n,u,v,?_⟩
  dsimp only
  refine ⟨fun i => ?_, fun i j => ?_, fun i j => ?_, fun i => ?_⟩
  · simpa only [hu] using cover i
  · rw [hu]
    exact ne ⟨i,j⟩
  · exact ⟨smaller_triv D (show X.basicOpen (chartExpression (fun k => allRatio g k i) (u i j)) ≤ X.basicOpen (s i j) by rw [hu]) (triv ⟨i,j⟩)⟩
  · have hr : relations (fun k => allRatio g k i) (E i.val) := patch i.val
    unfold relations at hr
    rw [← hr]
    apply RingHom.mem_ker.mpr
    change aeval (fun k => allRatio g k i) _ = (0 : Γ(X,projectiveOpen g i))
    simp only [map_sub,map_sum,map_mul,map_one,expression_aeval,hu,hv,ha,sub_self]
#print axioms principal_formulas19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

