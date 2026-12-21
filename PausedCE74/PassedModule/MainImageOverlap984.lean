import MainPointOverlap984
import Q473Plus.Effect.ProjectiveTuple
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem mainImageOverlap984 {K L I : Type} [Field K] [Field L] [Algebra K L]
    [Fintype I] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of L)) (g : X ⟶ projective I)
    (F : CanonicalFrames934 π g) (e : ℕ) (he : 0 < e)
    {c n : ℕ} (y : Fin c → L) (E : List (Formula K (Fin (n+1) ⊕ Fin c)))
    (w : Fin (n+1) → L) (r : L)
    (van : ∀ p ∈ E.map (specializeGraphParameter y), chartExpression w p = 0)
    (inv : w 0 * r = 1) :
    letI := F.ne
    letI := baseField π
    let A := fun j => imageRing π (F.U j)
    let h := fun j => pivots g (F.idx j)
    let t := Classical.choose (atlas_frame_normalize_of_iso F.U F.D F.f F.hp F.i h)
    let f := chartFactor h t (-1,e)
    let V := fun j => F.U j ⊓ F.U F.i
    letI : ∀ j, Nonempty (V j) := fun j => ⟨⟨genericPoint X,F.hp j,F.hp F.i⟩⟩
    let C := fun j => imageRing π (V j)
    ∀ (x : ∀ j, Fin (n+1) → A j), Algebra.adjoin L (Set.range (x F.i)) = ⊤ →
      relations (x F.i) (E.map (specializeGraphParameter y)) →
      ∀ unit : ∀ j, (C j)ˣ, (∀ j, ((unit j : C j) : X.functionField) = f j / f F.i) →
      (∀ j, (x j 0 : X.functionField) = (x F.i 0 : X.functionField) *
        ((unit j : C j) : X.functionField)) → RegularCanonicalCover934 π g := by
  letI := F.ne
  letI := baseField π
  dsimp only
  let A := fun j => imageRing π (F.U j)
  let h := fun j => pivots g (F.idx j)
  let t := Classical.choose (atlas_frame_normalize_of_iso F.U F.D F.f F.hp F.i h)
  let f := chartFactor h t (-1,e)
  let V := fun j => F.U j ⊓ F.U F.i
  letI : ∀ j, Nonempty (V j) := fun j => ⟨⟨genericPoint X,F.hp j,F.hp F.i⟩⟩
  let C := fun j => imageRing π (V j)
  have left (j) : A j ≤ C j := image_mono π (show V j ≤ F.U j from inf_le_left)
  have right (j) : A F.i ≤ C j := image_mono π (show V j ≤ F.U F.i from inf_le_right)
  intro x full rel unit ratio compat
  have hf (j) : f j ≠ 0 := (h j ^ (-1 : ℤ) * t j ^ (e : ℤ) : X.functionFieldˣ).ne_zero
  obtain ⟨_,s,⟨hs,_,reg,_⟩,_⟩ := mainPointOverlap984 y E w r van inv A F.i x full rel
    f hf C left right unit ratio (fun j => Subtype.ext (compat j))
  exact .mk F.U F.ne F.idx F.sub F.D F.can F.f F.cover F.i ⟨e,he,s,hs,reg⟩

#print axioms mainImageOverlap984
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
