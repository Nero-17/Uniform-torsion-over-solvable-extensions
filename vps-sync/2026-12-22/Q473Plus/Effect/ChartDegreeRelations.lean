import Mathlib

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {I J K : Type*} [Field K] {d : ℕ}
    (L : (I → K) ≃ₗ[K] ↥(homogeneousSubmodule J K d)) (P : Ideal (MvPolynomial J K))

noncomputable def degreeRelations : Submodule K (I → K) :=
  (P.restrictScalars K).comap ((homogeneousSubmodule J K d).subtype.comp L.toLinearMap)

theorem degreeRelations_image :
    ((homogeneousSubmodule J K d).subtype.comp L.toLinearMap) ''
        (degreeRelations L P : Set (I → K)) =
      (↑(P.restrictScalars K ⊓ homogeneousSubmodule J K d) : Set (MvPolynomial J K)) := by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨hx, (L x).property⟩
  · rintro ⟨hp,hd⟩
    obtain ⟨x,hx⟩ := L.surjective ⟨p,hd⟩
    have he : (L x).val = p := congrArg Subtype.val hx
    refine ⟨x,?_,he⟩
    change (L x).val ∈ P.restrictScalars K
    rw [he]
    exact hp

theorem degreeRelations_finrank :
    Module.finrank K ↥(degreeRelations L P) =
      Module.finrank K ↥(P.restrictScalars K ⊓ homogeneousSubmodule J K d) := by
  let F : ↥(degreeRelations L P) →ₗ[K] ↥(P.restrictScalars K ⊓ homogeneousSubmodule J K d) :=
    { toFun := fun x => ⟨(L x.val).val, x.property, (L x.val).property⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact congrArg (fun z : ↥(homogeneousSubmodule J K d) => z.val) (map_add L x.val y.val)
      map_smul' := by
        intro a x
        apply Subtype.ext
        exact congrArg (fun z : ↥(homogeneousSubmodule J K d) => z.val) (map_smul L a x.val) }
  have bij : Function.Bijective F := by
    constructor
    · intro x y h
      exact Subtype.ext (L.injective (Subtype.ext (congrArg (fun z : ↥(P.restrictScalars K ⊓ homogeneousSubmodule J K d) => z.val) h)))
    · intro p
      have h : p.val ∈ ((homogeneousSubmodule J K d).subtype.comp L.toLinearMap) ''
          (degreeRelations L P : Set (I → K)) := by
        rw [degreeRelations_image]
        exact p.property
      obtain ⟨x,hx,he⟩ := h
      exact ⟨⟨x,hx⟩, Subtype.ext he⟩
  exact (LinearEquiv.ofBijective F bij).finrank_eq

end Q473Plus.Effect.Atlas.Query


