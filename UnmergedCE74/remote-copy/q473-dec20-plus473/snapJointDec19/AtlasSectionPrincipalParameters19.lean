import AtlasSectionCoverBuild19
import AtlasSectionPrincipalFormulas19
import AtlasCoeffEncode
import AtlasParamPull
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 4200
theorem principal_parameters19 {K : Type} [Field K] [Algebra K ℂ] {b c : ℕ}
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of ℂ))
    (g : X ⟶ projective (Fin b)) [IsClosedImmersion (prod.lift π g)]
    (D : X.Modules) (can : fixedCanonical π D)
    (E : Fin b → List (Formula ℂ (Fin b)))
    (patch : allPatchRelations π g (Equiv.refl _) E)
    (z : Fin c → ℂ) (T : Fin b → List (Formula K (Fin b ⊕ Fin c)))
    (eq : ∀ i, (T i).map (specializeGraphParameter z) = E i)
    (ft : ∀ i : live g, letI := (baseRing π (projectiveOpen g i)).toAlgebra
          Algebra.FiniteType ℂ Γ(X,projectiveOpen g i)) :
    ∃ (d : ℕ) (w : Fin d → ℂ) (n : live g → ℕ)
      (u v : ∀ i, Fin (n i) → Formula K (Fin b ⊕ Fin (c+d))),
      ∀ i : live g, Query.holds id (sectionCoverQuery19
        ((T i.val).map (fun p => p.relabel (Sum.map id (Fin.castAdd d)))) (u i) (v i))
        (Fin.append z w) := by
  classical
  letI : ∀ i : live g, Algebra ℂ Γ(X,projectiveOpen g i) :=
    fun i => (baseRing π (projectiveOpen g i)).toAlgebra
  obtain ⟨n,U,V,cover,ne,triv,identity⟩ := principal_formulas19 π g D can E patch
  let J := Σ i, Fin (n i)
  let P : (J ⊕ J) → Formula ℂ (Fin b) :=
    Sum.elim (fun j => U j.1 j.2) (fun j => V j.1 j.2)
  obtain ⟨d,w,W,hW⟩ := encodeComplexFamily K (fun _ : J ⊕ J => b) P
  let y := Fin.append z w
  let u := fun i (j : Fin (n i)) => (W (.inl ⟨i,j⟩)).relabel (Sum.map id (Fin.natAdd c))
  let v := fun i (j : Fin (n i)) => (W (.inr ⟨i,j⟩)).relabel (Sum.map id (Fin.natAdd c))
  have left : y ∘ Fin.castAdd d = z := by funext j; simp [y]
  have right : y ∘ Fin.natAdd c = w := by funext j; simp [y]
  have hu (i : live g) (j : Fin (n i)) : specializeGraphParameter y (u i j) = U i j := by
    unfold u
    rw [specializeGraphParameter_relabel,right,hW]
    rfl
  have hv (i : live g) (j : Fin (n i)) : specializeGraphParameter y (v i j) = V i j := by
    unfold v
    rw [specializeGraphParameter_relabel,right,hW]
    rfl
  refine ⟨d,w,n,u,v,?_⟩
  intro i
  letI : Nonempty (projectiveOpen g i) := i.property
  letI : Algebra.FiniteType ℂ Γ(X,projectiveOpen g i) := ft i
  let x := fun j => allRatio g j i
  have full : Algebra.adjoin ℂ (Set.range x) = ⊤ :=
    all_chart_generates π g (Equiv.refl _) i.val
  have same := specializeGraphParameter_relabel_list (Fin.castAdd d) y (T i.val)
  rw [left,eq] at same
  have hy : algebraMap ℂ ℂ ∘ y = y := by funext j; rfl
  change Query.holds id _ y
  rw [← hy]
  refine sectionCoverQuery19_build y _ (u i) (v i) x full ?_ ?_ ?_
  · rw [same]
    exact patch i.val
  · intro j
    rw [hu]
    exact ne i j
  · simp only [hu,hv,same]
    exact identity i
#print axioms principal_parameters19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
