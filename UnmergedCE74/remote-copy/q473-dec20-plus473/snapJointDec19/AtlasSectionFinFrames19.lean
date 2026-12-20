import AtlasSectionPrincipal19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
theorem canonical_fin_frames19 {K I : Type} [Field K] [Fintype I]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of K))
    (g : X ⟶ projective I) [IsClosedImmersion (prod.lift π g)]
    (D : X.Modules) (can : fixedCanonical π D)
    (k : live g) (hk : genericPoint X ∈ projectiveOpen g k) :
    ∃ (r : ℕ) (U : Fin r → X.Opens) (_ne : ∀ j, Nonempty (U j))
      (idx : Fin r → live g) (_sub : ∀ j, U j ≤ projectiveOpen g (idx j))
      (i : Fin r) (_ui : U i ≤ projectiveOpen g k)
      (_f : ∀ j, SheafOfModules.over D (U j) ≅ SheafOfModules.unit _),
      iSup U = ⊤ ∧ ∀ j, genericPoint X ∈ U j := by
  classical
  letI := baseField π
  obtain ⟨n,s,charts,cover,_,ne,triv,hp,_⟩ := canonical_principal19 π g D can
  let J := Σ j, Fin (n j)
  let e := Fintype.equivFin J
  let W := fun j : J => X.basicOpen (s j.1 j.2)
  have sub (j : J) : W j ≤ projectiveOpen g j.1 := by
    rw [← charts j.1]
    exact le_iSup (fun a => X.basicOpen (s j.1 a)) j.2
  rw [← charts k] at hk
  obtain ⟨a,_⟩ := TopologicalSpace.Opens.mem_iSup.mp hk
  refine ⟨Fintype.card J,fun j => W (e.symm j),fun j => ne (e.symm j),
    fun j => (e.symm j).1,fun j => sub (e.symm j),e ⟨k,a⟩,?_,
    fun j => triv (e.symm j),?_,fun j => hp (e.symm j)⟩
  · simpa only [Equiv.symm_apply_apply] using sub (⟨k,a⟩ : J)
  · apply top_unique
    have hW : iSup W = ⊤ := cover
    rw [← hW]
    apply iSup_le
    intro j
    simpa only [Equiv.symm_apply_apply] using
      (le_iSup (fun q => W (e.symm q)) (e j))
#print axioms canonical_fin_frames19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
