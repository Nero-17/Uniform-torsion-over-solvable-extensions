import MainChosenFrames934
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

theorem frameUnitTransfer934 {J L F : Type} [Field L] [Field F] [Algebra L F]
    (A : J → Subalgebra L F) (f f' u : J → F) (c : F) (hc : c ≠ 0)
    (hu : ∀ j, u j ∈ A j) (hui : ∀ j, (u j)⁻¹ ∈ A j)
    (hun : ∀ j, u j ≠ 0) (eq : ∀ j, f' j = c * f j * u j) (s : F) :
    (∀ j, s * f j ∈ A j) ↔ ∀ j, s / c * f' j ∈ A j := by
  have he : ∀ j, s / c * f' j = s * f j * u j := by
    intro j
    rw [eq j, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ s hc]
  constructor
  · intro h j
    rw [he j]
    exact (A j).mul_mem (h j) (hu j)
  · intro h j
    have hm := (A j).mul_mem (h j) (hui j)
    rwa [he j, mul_assoc, mul_inv_cancel₀ (hun j), mul_one] at hm

theorem frameMatching934 {J L F : Type} [Field L] [Field F] [Algebra L F]
    (A : J → Subalgebra L F) (f : J → F) (hf : ∀ j, f j ≠ 0)
    (a : ∀ j, A j) (i : J) (hi : (a i : F) ≠ 0)
    (cross : ∀ j, (a j : F) * f i = (a i : F) * f j) :
    ∃! s : F, s ≠ 0 ∧ (∀ j, (a j : F) = s * f j) ∧
      (∀ j, s * f j ∈ A j) ∧ ∀ j, (a j : F) / f j = s := by
  have eq (j : J) : (a j : F) = (a i : F) / f i * f j := by
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff (hf i)).mpr (cross j)
  refine ⟨(a i : F) / f i,⟨div_ne_zero hi (hf i),eq,?_,?_⟩,?_⟩
  · intro j
    rw [← eq j]
    exact (a j).property
  · intro j
    exact (div_eq_iff (hf j)).mpr (eq j)
  · intro s h
    exact (h.2.2.2 i).symm

theorem frameRegularOfMatching934 {L I : Type} [Field L] [Fintype I]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of L)) (g : X ⟶ projective I)
    (F : CanonicalFrames934 π g) (e : ℕ) :
    letI := F.ne
    letI := baseField π
    let h := fun j => pivots g (F.idx j)
    let t := Classical.choose (atlas_frame_normalize_of_iso F.U F.D F.f F.hp F.i h)
    let A := fun j => imageRing π (F.U j)
    ∀ a : ∀ j, A j, (a F.i : X.functionField) ≠ 0 →
      (∀ j, (a j : X.functionField) * chartFactor h t (-1,e) F.i =
        (a F.i : X.functionField) * chartFactor h t (-1,e) j) →
      frameRegular934 π g F e := by
  letI := F.ne
  letI := baseField π
  dsimp only
  let h := fun j => pivots g (F.idx j)
  let t := Classical.choose (atlas_frame_normalize_of_iso F.U F.D F.f F.hp F.i h)
  let A := fun j => imageRing π (F.U j)
  intro a hi cross
  obtain ⟨s,⟨hs,_,reg,_⟩,_⟩ := frameMatching934 A (chartFactor h t (-1,e))
    (fun j => (h j ^ (-1 : ℤ) * t j ^ (e : ℤ) : X.functionFieldˣ).ne_zero) a F.i hi cross
  exact ⟨s,hs,reg⟩

#print axioms frameRegularOfMatching934
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
