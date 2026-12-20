import HilbertFineMap

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas
namespace FineHilbertRepresentation

variable {K : Type} [Field K] {Y : Scheme.{0}} {q : Y ⟶ Spec (.of K)}
    (H : FineHilbertRepresentation q)

noncomputable def universalClass1120 : H.Family q :=
  (H.classify q).symm ⟨𝟙 Y, Category.id_comp q⟩

theorem universalFibre1120 {L : Type} [Field L] [Algebra K L]
    (y : markedPoints q L) :
    H.classify _ (H.fibre H.universalClass1120 y) = y := by
  apply Subtype.ext
  rw [H.naturality, universalClass1120, Equiv.apply_symm_apply]
  exact Category.comp_id _

noncomputable def pointEmbedding1120 (L : Type) [Field L] [Algebra K L] :
    markedPoints q L ↪ H.Family (Spec.map (CommRingCat.ofHom (algebraMap K L))) where
  toFun y := H.fibre H.universalClass1120 y
  inj' := by
    intro x y h
    exact (H.universalFibre1120 x).symm.trans
      ((congrArg (H.classify _) h).trans (H.universalFibre1120 y))

theorem recoverFamily1120 {L : Type} [Field L] [Algebra K L]
    (F : H.Family (Spec.map (CommRingCat.ofHom (algebraMap K L)))) :
    H.pointEmbedding1120 L (H.classify _ F) = F := by
  apply (H.classify _).injective
  exact H.universalFibre1120 (H.classify _ F)

end FineHilbertRepresentation
end Q473Plus.Effect.Payload

