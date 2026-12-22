import Q473Plus.Effect.ProductBetti
import Q473Plus.Effect.GroundCornerTables
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473Plus.Effect.Coleman
variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    {E : Type} [Ring E] (identify : E ≃+* ↥(geometricEndRing A))

noncomputable def invariantGround :
    ↥(invariantRing (realConjugation A identify)) ≃+* ↥(groundOrder A) := by
  let f : ↥(invariantRing (realConjugation A identify)) →+* ↥(groundOrder A) :=
    { toFun := fun x => ⟨(identify x.val).val,by
        rw [ground_fixed]
        refine ⟨(identify x.val).property,?_⟩
        intro a _ y
        have h := realConjugation_apply A identify a x.val y
        rw [x.property a] at h
        exact h⟩
      map_one' := Subtype.ext (congrArg (fun z : geometricEndRing A => z.val) (map_one identify))
      map_zero' := Subtype.ext (congrArg (fun z : geometricEndRing A => z.val) (map_zero identify))
      map_add' := fun x y => Subtype.ext (congrArg (fun z : geometricEndRing A => z.val) (map_add identify x.val y.val))
      map_mul' := fun x y => Subtype.ext (congrArg (fun z : geometricEndRing A => z.val) (map_mul identify x.val y.val)) }
  refine RingEquiv.ofBijective f ⟨fun _ _ h => Subtype.ext (identify.injective
    (Subtype.ext (congrArg (fun z : groundOrder A => z.val) h))),?_⟩
  rintro ⟨b,u,rfl⟩
  obtain ⟨x,hx⟩ := identify.surjective ⟨u.pts,u.asEnd.property.1⟩
  refine ⟨⟨x,?_⟩,Subtype.ext (congrArg (fun z : geometricEndRing A => z.val) hx)⟩
  intro a
  apply identify.injective
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro z
  obtain ⟨y,rfl⟩ := (MulAction.surjective a : Function.Surjective (fun y : A.Points => a • y)) z
  refine (realConjugation_apply A identify a x y).trans ?_
  rw [hx]
  exact (u.equivariant a y).symm

@[simp] theorem invariantGround_apply (x : invariantRing (realConjugation A identify))
    (y : A.Points) : (invariantGround A identify x).val y = (identify x.val).val y := rfl
end Q473Plus.Effect.RankTables
