import AtlasSectionGate19
import AtlasSectionTransport19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Atlas Atlas.Query
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
theorem sectionGate19_realize {K L Ω : Type} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω] [IsAlgClosed Ω]
    {b c d : ℕ} {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of L)) (g : X ⟶ projective (Fin b))
    [IsClosedImmersion (prod.lift π g)]
    (f : Fin c → Fin d) (y : Fin d → L) (T : Fin b → List (Formula K (Fin b ⊕ Fin c)))
    (patch : allPatchRelations π g (Equiv.refl _)
      (fun j => (T j).map (specializeGraphParameter (y ∘ f))))
    (P : Fin b → Prop) (n : {i // P i} → ℕ)
    (u v : ∀ i, Fin (n i) → Formula K (Fin b ⊕ Fin d))
    (pass : let S := fun i => (T i).map (fun p => p.relabel (Sum.map id f))
            Query.holds id (sectionGate19 P S
              (fun i => sectionCoverQuery19 (S i.val) (u i) (v i))) (algebraMap L Ω ∘ y)) :
    ∃ e : {i // P i} ≃ live g, (∀ i, (e i).val = i.val) ∧
      ∀ i : {i // P i}, IsAffineOpen (projectiveOpen g (e i)) →
        letI := (baseRing π (projectiveOpen g (e i))).toAlgebra
        let s := fun j => chartExpression (fun l => allRatio g l (e i))
          (specializeGraphParameter y (u i j))
        (⨆ j, X.basicOpen (s j)) = projectiveOpen g (e i) ∧
          ∀ j, Nonempty (X.basicOpen (s j)) := by
  let S := fun i => (T i).map (fun p => p.relabel (Sum.map id f))
  have hp : allPatchRelations π g (Equiv.refl _)
      (fun i => (S i).map (specializeGraphParameter y)) := by
    simpa only [S,specializeGraphParameter_relabel_list] using patch
  obtain ⟨alive,cert⟩ := (sectionGate19_iff (Ω := Ω) π g y S hp P
    (fun i => sectionCoverQuery19 (S i.val) (u i) (v i))).mp pass
  let e : {i // P i} ≃ live g := liveEquiv19 P _ alive
  refine ⟨e,fun _ => rfl,?_⟩
  intro i aff
  letI : Nonempty (projectiveOpen g (e i)) := (e i).property
  letI := (baseRing π (projectiveOpen g (e i))).toAlgebra
  let x := fun j => allRatio g j (e i)
  have full : Algebra.adjoin L (Set.range x) = ⊤ :=
    all_chart_generates π g (Equiv.refl _) (e i).val
  letI := sectionFinite19 x full
  exact sectionCoverQuery19_realize aff y (S i.val) (u i) (v i) x full (hp i.val) (cert i)
#print axioms sectionGate19_realize
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
