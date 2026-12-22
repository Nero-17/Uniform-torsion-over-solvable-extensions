import Q473Plus.Effect.ProjectedDominance
import Q473Plus.Effect.AssignmentGate
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas Cardinal
variable {L Ω R D : Type} [Field L] [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
    [Countable L] [CommRing R] [Algebra L R] [DecidableEq R]
    [CommRing D] [Algebra L D] [IsDomain D] {d p : ℕ}

def mapGate (solve : Query L Empty → Bool)
    (E : List (Formula L (Fin d))) (r : Fin p → R) (F : List (Formula L (Fin p)))
    (G : Fin d → Formula L (Fin p)) (q : Formula L (Fin d)) : Bool :=
  assignmentGate E r G && genericTest solve E (projectedChart F G) (true,q)

theorem mapGate_iff (large : ℵ₀ < #Ω) (solve : Query L Empty → Bool)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    {T : Scheme.{0}} [IsIntegral T]
    (k : Spec (CommRingCat.of D) ⟶ T) [IsOpenImmersion k]
    (x : Fin d → D) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (E : List (Formula L (Fin d))) (source : relations x E)
    (r : Fin p → R) (span : Algebra.adjoin L (Set.range r) = ⊤)
    (F : List (Formula L (Fin p))) (rel : relations r F)
    (G : Fin d → Formula L (Fin p)) :
    (∃ q, mapGate solve E r F G q = true) ↔
      ∃ σ : D →ₐ[L] R, (∀ i, σ (x i) = chartExpression r (G i)) ∧
        IsDominant (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ k) := by
  simp only [mapGate,Bool.and_eq_true_iff]
  constructor
  · rintro ⟨q,h,hq⟩
    obtain ⟨σ,hg,_⟩ := (assignmentGate_iff x full E source r G).mp h
    refine ⟨σ,hg,(candidate_dominant_iff k σ.toRingHom).mpr ?_⟩
    exact (exists_projectedChart_iff large solve correct σ x full E source r span F rel G
      (fun i => (hg i).symm)).mp ⟨q,hq⟩
  · rintro ⟨σ,hg,dom⟩
    obtain ⟨q,hq⟩ := (exists_projectedChart_iff large solve correct σ x full E source r span F rel G
      (fun i => (hg i).symm)).mpr ((candidate_dominant_iff k σ.toRingHom).mp dom)
    refine ⟨q,?_,hq⟩
    simp only [assignmentGate,List.all_eq_true,decide_eq_true_eq]
    exact (algebra_assignment x full E source _).mpr ⟨σ,hg⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
