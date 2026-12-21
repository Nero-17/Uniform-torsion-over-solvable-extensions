import MainChosenFrames934
import Q473Plus.Effect.SchemeCitations
import Q473Plus.Effect.SmoothInputs

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem mainAffineRegular934 {K I : Type} [Field K] [Fintype I]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of K))
    (g : X ⟶ projective I) [IsClosedImmersion (prod.lift π g)]
    [Smooth π] [IsProper π] (refs : SchemeCitations)
    (D : X.Modules) (can : fixedCanonical π D)
    (dim : ℕ) (hd : 0 < dim) (dimension : topologicalKrullDim X = dim)
    (general : ratioDimension π D = dim) :
    ∃ F : CanonicalFrames934 π g, F.D = D ∧ (∀ j, IsAffineOpen (F.U j)) ∧
      ∃ a : ℕ, 0 < a ∧ frameRegular934 π g F a := by
  classical
  letI := baseField π
  obtain ⟨n,s,charts,cover,inh,ne,triv,hp,_⟩ := canonical_principal19 π g D can
  let J := Σ j, Fin (n j)
  let e := Fintype.equivFin J
  let W := fun j : J => X.basicOpen (s j.1 j.2)
  let U := fun j => W (e.symm j)
  let idx := fun j => (e.symm j).1
  let i := e (Classical.choice inh)
  let f := fun j => triv (e.symm j)
  let hp' := fun j => hp (e.symm j)
  have sub (j) : U j ≤ projectiveOpen g (idx j) := X.basicOpen_le _
  have aff (j) : IsAffineOpen (U j) := (projective_affine g π (idx j)).basicOpen _
  have cov : iSup U = ⊤ := by
    apply top_unique
    have hW : iSup W = ⊤ := cover
    rw [← hW]
    apply iSup_le
    intro j
    simpa only [U,Equiv.symm_apply_apply] using (le_iSup U (e j))
  letI nu : ∀ j, Nonempty (U j) := fun j => ne (e.symm j)
  let F : CanonicalFrames934 π g := ⟨D,can,_,U,nu,idx,sub,i,f,cov,hp'⟩
  let h := fun j => pivots g (idx j)
  let t := Classical.choose (atlas_frame_normalize_of_iso U D f hp' i h)
  have norm := Classical.choose_spec (atlas_frame_normalize_of_iso U D f hp' i h)
  let H := fun j => (h j : X.functionField)⁻¹
  obtain ⟨_,⟨a,ha,y,hy,ny⟩,_⟩ := smooth_inputs π D U f hp' t
    (by
      intro j k
      have fac (l) : chartFactor h t (0,1) l = (t l : X.functionField) := by
        simp [chartFactor]
      rw [← fac j, ← fac k]
      exact norm j k) (scheme_references refs) cov i dimension hd general h H
    (fun j => ⟨j,rfl⟩) aff
  exact ⟨F,rfl,aff,a,ha,y,ny,hy⟩

theorem mainNegativeFromGeneral934 {K I : Type} [Field K] [Fintype I]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of K))
    (g : X ⟶ projective I) [IsClosedImmersion (prod.lift π g)]
    [Smooth π] [IsProper π] (refs : SchemeCitations)
    (dim : ℕ) (hd : 0 < dim) (dimension : topologicalKrullDim X = dim)
    (general : ∃ D, fixedCanonical π D ∧ ratioDimension π D = dim) :
    NegativeSectionProof π dim := by
  obtain ⟨D,can,gen⟩ := general
  obtain ⟨F,_,_,a,ha,reg⟩ := mainAffineRegular934 π g refs D can dim hd dimension gen
  have cert : RegularCanonicalCover934 π g :=
    .mk F.U F.ne F.idx F.sub F.D F.can F.f F.cover F.i ⟨a,ha,reg⟩
  exact cert.negative dim

#print axioms mainNegativeFromGeneral934
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
