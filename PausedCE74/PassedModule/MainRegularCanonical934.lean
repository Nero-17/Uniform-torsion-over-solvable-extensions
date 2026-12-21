import AtlasSectionActual
import AtlasSectionProjective
import AtlasSectionFrameSpan

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 4200
set_option backward.isDefEq.respectTransparency false

inductive RegularCanonicalCover934 {L : Type} [Field L] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of L)) {I : Type} (g : X ⟶ projective I) : Prop where
  | mk {r : ℕ} (U : Fin r → X.Opens) (ne : ∀ j, Nonempty (U j))
    (idx : Fin r → live g) (sub : ∀ j, U j ≤ projectiveOpen g (idx j))
    (D : X.Modules) (can : fixedCanonical π D)
    (f : ∀ j, SheafOfModules.over D (U j) ≅ SheafOfModules.unit _)
    (cover : iSup U = ⊤) (i : Fin r)
    (regular :
      letI := ne
      letI := baseField π
      let hp : ∀ j, genericPoint X ∈ U j := fun j =>
        ((genericPoint_spec X).mem_open_set_iff (U j).isOpen).mpr (by simpa using ne j)
      let h := fun j => pivots g (idx j)
      let t := Classical.choose (atlas_frame_normalize_of_iso U D f hp i h)
      ∃ (e : ℕ), 0 < e ∧ ∃ s : X.functionField, s ≠ 0 ∧
        ∀ j, s * chartFactor h t (-1,e) j ∈ imageRing π (U j)) :
    RegularCanonicalCover934 π g

theorem RegularCanonicalCover934.negative {L : Type} [Field L] {X : Scheme.{0}} [IsIntegral X]
    {π : X ⟶ Spec (CommRingCat.of L)} {I : Type} [Fintype I] {g : X ⟶ projective I}
    [IsProper π] [IsClosedImmersion (prod.lift π g)]
    (v : RegularCanonicalCover934 π g) (dim : ℕ) : NegativeSectionProof π dim := by
  classical
  cases v with
  | mk U ne idx sub D can f cover i regular =>
    letI := ne
    letI := baseField π
    let hp : ∀ j, genericPoint X ∈ U j := fun j =>
      ((genericPoint_spec X).mem_open_set_iff (U j).isOpen).mpr (by simpa using ne j)
    let h := fun j => pivots g (idx j)
    let t := Classical.choose (atlas_frame_normalize_of_iso U D f hp i h)
    have norm := Classical.choose_spec (atlas_frame_normalize_of_iso U D f hp i h)
    let d := (Fintype.equivFin (live g)).symm
    let A := fun j => imageRing π (U j)
    obtain ⟨e,he,s,hs,reg⟩ := regular
    let a : ∀ j, A j := fun j => ⟨s * chartFactor h t (-1,e) j,reg j⟩
    refine negative_of_local_evaluation (Ω := X.functionField) π dim U g idx t i d D can f
      cover hp norm (RingHom.id X.functionField) e he
      ⟨projective_tuple_regular π U g idx sub t d,a,(A i).val,?_,?_⟩
    · exact mul_ne_zero hs (show chartFactor h t (-1,e) i ≠ 0 from
        (h i ^ (-1 : ℤ) * t i ^ (e : ℤ) : X.functionFieldˣ).ne_zero)
    · intro j
      change s * chartFactor h t (-1,e) j * chartFactor h t (-1,e) i =
        s * chartFactor h t (-1,e) i * chartFactor h t (-1,e) j
      exact mul_right_comm _ _ _

#print axioms RegularCanonicalCover934.negative
end Q473Plus.Effect.Payload
