import Q473HilbertMarkedMeet
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory
variable {K L : Type} [Field K] [Field L] [Algebra K L] {X : Scheme.{0}}
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))

noncomputable def hilbertLocalMarkedImage473 (i : U.I₀) (z : markedPoints (U.f i ≫ p) L) :
    markedPoints p L :=
  ⟨z.val ≫ U.f i, by rw [Category.assoc]; exact z.property⟩

theorem hilbertLocalMarkedImageEmb473 {P : Scheme.{0}} (emb : X ⟶ P)
    (i : U.I₀) (z : markedPoints (U.f i ≫ p) L) :
    (hilbertLocalMarkedImage473 U p i z).val ≫ emb = z.val ≫ U.f i ≫ emb :=
  Category.assoc _ _ _

end Q473Plus.Effect.Payload
