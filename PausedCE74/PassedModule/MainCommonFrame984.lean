import MainFrameRatio984
import MainActualParameters984
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem mainCommonFrame984 {L I : Type} [Field L] [Fintype I]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of L))
    [LocallyOfFiniteType π] (g : X ⟶ projective I) [IsClosedImmersion (prod.lift π g)]
    (F : CanonicalFrames934 π g) (e : ℕ) :
    letI := baseField π
    let h := fun k => pivots g (F.idx k)
    let t := Classical.choose (atlas_frame_normalize_of_iso F.U F.D F.f F.hp F.i h)
    let f := chartFactor h t (-1,e)
    ∃ (W : X.Opens) (hw : genericPoint X ∈ W), IsAffineOpen W ∧ (∀ j, W ≤ F.U j) ∧
      letI : Nonempty W := ⟨⟨genericPoint X,hw⟩⟩
      let C := imageRing π W
      Algebra.FiniteType L C ∧ ∃ u : Fin F.r → Fin F.r → Cˣ,
        (∀ i j, ((u i j : C) : X.functionField) = f j / f i) ∧
        (∀ i, u i i = 1) ∧ (∀ i j k, u i j * u j k = u i k) := by
  classical
  letI := baseField π
  let h := fun k => pivots g (F.idx k)
  let t := Classical.choose (atlas_frame_normalize_of_iso F.U F.D F.f F.hp F.i h)
  let f := chartFactor h t (-1,e)
  let V : X.Opens := ⟨⋂ j : Fin F.r, (F.U j : Set X),
    isOpen_iInter_of_finite (fun j => (F.U j).isOpen)⟩
  have hv : genericPoint X ∈ (V : Set X) := Set.mem_iInter.mpr F.hp
  obtain ⟨_,⟨W,aff,rfl⟩,hw,sub⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hv V.isOpen
  letI : Nonempty W := ⟨⟨genericPoint X,hw⟩⟩
  have le (j) : W ≤ F.U j := by
    intro x hx
    exact Set.mem_iInter.mp (show x ∈ ⋂ k : Fin F.r, (F.U k : Set X) from sub hx) j
  let C := imageRing π W
  have units (i j : Fin F.r) : ∃ u : Cˣ, ((u : C) : X.functionField) = f j / f i :=
    mainFrameUnit984 π g F e i j W (le i) (le j)
  choose u hu using units
  have nz (j) : f j ≠ 0 := (h j ^ (-1 : ℤ) * t j ^ (e : ℤ) : X.functionFieldˣ).ne_zero
  refine ⟨W,hw,aff,le,mainAffineImageFinite984 π W aff,u,hu,?_,?_⟩
  · intro i
    apply Units.ext
    apply Subtype.ext
    change ((u i i : C) : X.functionField) = 1
    rw [hu,div_self (nz i)]
  · intro i j k
    apply Units.ext
    apply Subtype.ext
    change ((u i j : C) : X.functionField) * ((u j k : C) : X.functionField) =
      ((u i k : C) : X.functionField)
    rw [hu,hu,hu,mul_comm,← mul_div_assoc,div_mul_cancel₀ _ (nz j)]

#print axioms mainCommonFrame984
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
