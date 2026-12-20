import AtlasSectionRestrict19
import Q473Plus.Effect.FiniteRefinement
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 4200
theorem canonical_principal19 {K I : Type} [Field K] [Fintype I]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of K))
    (g : X ⟶ projective I) [IsClosedImmersion (prod.lift π g)]
    (D : X.Modules) (can : fixedCanonical π D) :
    letI := baseField π
    ∃ (n : live g → ℕ) (s : ∀ i, Fin (n i) → Γ(X,projectiveOpen g i)),
      (∀ i, (⨆ k, X.basicOpen (s i k)) = projectiveOpen g i) ∧
      let J := Σ i, Fin (n i)
      let U := fun j : J => X.basicOpen (s j.1 j.2)
      iSup U = ⊤ ∧ Nonempty J ∧
      ∃ (ne : ∀ j, Nonempty (U j))
        (triv : ∀ j, SheafOfModules.over D (U j) ≅ SheafOfModules.unit _),
        letI := ne
        let A := fun j => imageRing π (U j)
        let h := fun j : J => pivots g j.1
        let p := genericPoint X
        ∃ (hp : ∀ i, p ∈ U i) (t f : J → X.functionFieldˣ) (δ : J → ℕ)
          (ratios : ∀ i q, (f i : X.functionField) * (h q : X.functionField) ^ δ i ∈ A q),
          (∀ i, IsUnit (⟨_,ratios i i⟩ : A i)) ∧
          (∀ i q, (t i : X.functionField) / (t q : X.functionField) ∈
            Algebra.adjoin K (insert (((f i : X.functionField) * (h q : X.functionField) ^ δ i)⁻¹)
              (A q : Set X.functionField))) ∧
          ∀ i k, chartFactor h t (0,1) i • D.presheaf.germ _ p (hp i)
            (frameOfIso D (U i) (triv i)) =
          chartFactor h t (0,1) k • D.presheaf.germ _ p (hp k)
            (frameOfIso D (U k) (triv k)) := by
  classical
  letI := baseField π
  obtain ⟨n,s,hs,charts,cover,inh,⟨triv⟩⟩ := finite_refinement π g D can.1
  let J := Σ i, Fin (n i)
  letI : Nonempty J := inh
  refine ⟨n,s,charts,cover,inh,fun j => hs j.1 j.2,triv,?_⟩
  exact projective_overlap π g (J := J) Sigma.fst (fun j => s j.1 j.2)
    (fun j => hs j.1 j.2) D triv
#print axioms canonical_principal19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
