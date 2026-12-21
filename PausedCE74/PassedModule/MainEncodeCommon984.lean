import MainCommonFrame984
import MainOverlapParameters984
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem mainEncodeCommon984 {K I : Type} [Field K] [Algebra K ℂ] [Fintype I]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of ℂ))
    [LocallyOfFiniteType π] (g : X ⟶ projective I) [IsClosedImmersion (prod.lift π g)]
    (F : CanonicalFrames934 π g) (e : ℕ) {c : ℕ} (z : Fin c → ℂ) :
    letI := baseField π
    letI := F.ne
    let h := fun k => pivots g (F.idx k)
    let t := Classical.choose (atlas_frame_normalize_of_iso F.U F.D F.f F.hp F.i h)
    let f := chartFactor h t (-1,e)
    ∀ (a : ∀ j, imageRing π (F.U j)),
      (∀ j, (a j : X.functionField) * f F.i = (a F.i : X.functionField) * f j) →
      ∃ (W : X.Opens) (hw : genericPoint X ∈ W), IsAffineOpen W ∧ (∀ j, W ≤ F.U j) ∧
      letI : Nonempty W := ⟨⟨genericPoint X,hw⟩⟩
      ∃ (m d : ℕ) (v : Fin d → ℂ) (x : Fin F.r → Fin m → imageRing π W)
        (E : Fin F.r → List (Formula K (Fin m ⊕ Fin (c+d)))) (p q r s : Fin m),
        let y := Fin.append z v
        y ∘ Fin.castAdd d = z ∧
        (∀ j, Algebra.adjoin ℂ (Set.range (x j)) = ⊤) ∧
        (∀ j, relations (x j) ((E j).map (specializeGraphParameter y))) ∧
        (∀ j, (x j p : X.functionField) = (a j : X.functionField) ∧
          (x j q : X.functionField) = (a F.i : X.functionField) ∧ x j r = 1 ∧
          (x j s : X.functionField) = f j / f F.i) ∧
        ∀ j, Query.holds id (sectionGlueParam (E j) p q r s) y := by
  classical
  letI := baseField π
  letI := F.ne
  let h := fun k => pivots g (F.idx k)
  let t := Classical.choose (atlas_frame_normalize_of_iso F.U F.D F.f F.hp F.i h)
  let f := chartFactor h t (-1,e)
  dsimp only
  intro a cross
  obtain ⟨W,hw,aff,le,ft,u,hu,_,_⟩ := mainCommonFrame984 π g F e
  letI : Nonempty W := ⟨⟨genericPoint X,hw⟩⟩
  let C := imageRing π W
  letI : Algebra.FiniteType ℂ C := ft
  let b : Fin F.r → C := fun j => ⟨(a j : X.functionField),image_mono π (le j) (a j).property⟩
  have nz : f F.i ≠ 0 := (h F.i ^ (-1 : ℤ) * t F.i ^ (e : ℤ) : X.functionFieldˣ).ne_zero
  have eq (j) : b j = b F.i * (u F.i j : C) := by
    apply Subtype.ext
    change (a j : X.functionField) = (a F.i : X.functionField) * ((u F.i j : C) : X.functionField)
    rw [hu,← mul_div_assoc]
    exact (eq_div_iff nz).mpr (cross j)
  obtain ⟨m,d,v,x,E,p,q,r,s,left,full,rel,pos,test⟩ :=
    mainOverlapParameters984 (K := K) z (fun _ : Fin F.r => C) b (fun _ => b F.i) (u F.i) eq
  refine ⟨W,hw,aff,le,m,d,v,x,E,p,q,r,s,left,full,rel,?_,test⟩
  intro j
  obtain ⟨hp,hq,hr,hs⟩ := pos j
  rw [hp,hq,hs]
  exact ⟨rfl,rfl,hr,hu F.i j⟩

#print axioms mainEncodeCommon984
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

