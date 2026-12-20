import AtlasSectionGate19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
theorem principal_gate19 {K : Type} [Field K] [Algebra K ℂ] {b c : ℕ}
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of ℂ))
    (g : X ⟶ projective (Fin b)) [IsClosedImmersion (prod.lift π g)]
    (D : X.Modules) (can : fixedCanonical π D)
    (E : Fin b → List (Formula ℂ (Fin b)))
    (patch : allPatchRelations π g (Equiv.refl _) E)
    (z : Fin c → ℂ) (T : Fin b → List (Formula K (Fin b ⊕ Fin c)))
    (eq : ∀ i, (T i).map (specializeGraphParameter z) = E i) :
    ∃ (d : ℕ) (y : Fin (c+d) → ℂ) (n : live g → ℕ)
      (u v : ∀ i, Fin (n i) → Formula K (Fin b ⊕ Fin (c+d))),
      y ∘ Fin.castAdd d = z ∧
      let S := fun i => (T i).map (fun p => p.relabel (Sum.map id (Fin.castAdd d)))
      Query.holds id (sectionGate19 (fun i => Nonempty (g ⁻¹ᵁ coordOpen i)) S
        (fun i => sectionCoverQuery19 (S i.val) (u i) (v i))) y := by
  classical
  have ft : ∀ i : live g, letI := (baseRing π (projectiveOpen g i)).toAlgebra
          Algebra.FiniteType ℂ Γ(X,projectiveOpen g i) := by
    intro i
    letI := (baseRing π (projectiveOpen g i)).toAlgebra
    exact sectionFinite19 (fun j => allRatio g j i) (all_chart_generates π g (Equiv.refl _) i.val)
  obtain ⟨d,w,n,u,v,cert⟩ := principal_parameters19 π g D can E patch z T eq ft
  let y := Fin.append z w
  let S := fun i => (T i).map (fun p => p.relabel (Sum.map id (Fin.castAdd d)))
  have left : y ∘ Fin.castAdd d = z := by funext j; simp [y]
  have same : (fun i => (S i).map (specializeGraphParameter y)) = E := by
    funext i
    exact (specializeGraphParameter_relabel_list (Fin.castAdd d) y (T i)).trans
      (by rw [left,eq])
  have hp : allPatchRelations π g (Equiv.refl _)
      (fun i => (S i).map (specializeGraphParameter y)) := by rw [same]; exact patch
  refine ⟨d,y,n,u,v,left,?_⟩
  exact (sectionGate19_iff (Ω := ℂ) π g y S hp (fun i => Nonempty (g ⁻¹ᵁ coordOpen i))
    (fun i => sectionCoverQuery19 (S i.val) (u i) (v i))).mpr ⟨fun _ => Iff.rfl,cert⟩
#print axioms principal_gate19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
