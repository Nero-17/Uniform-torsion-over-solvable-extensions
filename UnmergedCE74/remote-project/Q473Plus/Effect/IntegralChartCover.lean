import Mathlib

namespace Q473Plus.Effect.Payload
open AlgebraicGeometry TopologicalSpace

theorem integral_chart_cover {X : Scheme.{0}} {ι : Type} (U : ι → X.Opens)
    (cover : iSup U = ⊤) (aff : ∀ i, Nonempty (U i) → IsAffineOpen (U i))
    (dom : ∀ i, Nonempty (U i) → IsDomain Γ(X,U i))
    (meet : ∀ i j, Nonempty (U i) → Nonempty (U j) → Nonempty (U i ⊓ U j : X.Opens))
    (ne : ∃ i, Nonempty (U i)) : IsIntegral X := by
  let V := fun i : {i // Nonempty (U i)} => U i.val
  have cov : IsOpenCover V := by
    change iSup V = ⊤
    apply top_unique
    intro x _
    have hx : x ∈ iSup U := by rw [cover]; trivial
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
    exact Opens.mem_iSup.mpr ⟨⟨i,⟨x,hi⟩⟩,hi⟩
  have localInt (i : {i // Nonempty (U i)}) : IsIntegral (V i : Scheme) := by
    let _ := dom i.val i.property
    exact IsIntegral.of_isIso (aff i.val i.property).isoSpec.inv
  have pre : PreirreducibleSpace X := by
    apply PreirreducibleSpace.of_isOpenCover _ cov
    · intro i
      exact (irreducibleSpace_of_isIntegral (V i : Scheme)).toPreirreducibleSpace
    · intro i j _ dis
      obtain ⟨x,hx⟩ := meet i.val j.val i.property j.property
      change x ∈ V i ⊓ V j at hx
      rw [dis.eq_bot] at hx
      exact hx
  obtain ⟨i,⟨x,hx⟩⟩ := ne
  have irr : IrreducibleSpace X := ⟨⟨x⟩⟩
  have red : AlgebraicGeometry.IsReduced X := by
    refine @AlgebraicGeometry.IsReduced.of_openCover X (X.openCoverOfIsOpenCover V cov) ?_
    intro j
    exact @isReduced_of_isIntegral (V j : Scheme) (localInt j)
  exact isIntegral_of_irreducibleSpace_of_isReduced X

end Q473Plus.Effect.Payload
