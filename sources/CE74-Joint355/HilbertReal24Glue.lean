import HilbertGluedIso
import HilbertOverlap

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- A transition between the framed presentations on two lifts over the
same point suffices for descent. The overlap need not be supplied separately. -/
theorem hilbert_real24_glue {K : Type} [Field K] {X Y : Scheme.{0}}
    [IsReduced X] (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (q : Y ⟶ Spec (.of K)) [IsSeparated q] (f : ∀ i, U.X i ⟶ Y)
    (mapBase : ∀ i, f i ≫ q = U.f i ≫ p)
    (Presentation : ∀ (F : Type) [Field F], Type)
    (read : ∀ (F : Type) [Field F] [IsAlgClosed F] (i : U.I₀),
      (Spec (.of F) ⟶ U.X i) → Presentation F)
    (equivalent : ∀ (F : Type) [Field F], Presentation F → Presentation F → Prop)
    (classify : ∀ (F : Type) [Field F], Presentation F → (Spec (.of F) ⟶ Y))
    (localClass : ∀ (F : Type) [Field F] [IsAlgClosed F] (i : U.I₀)
      (x : Spec (.of F) ⟶ U.X i), x ≫ f i = classify F (read F i x))
    (transition : ∀ (F : Type) [Field F] [IsAlgClosed F] (i j : U.I₀)
      (x : Spec (.of F) ⟶ U.X i) (y : Spec (.of F) ⟶ U.X j),
      x ≫ U.f i = y ≫ U.f j → equivalent F (read F i x) (read F j y))
    (invariant : ∀ (F : Type) [Field F] [IsAlgClosed F] (a b : Presentation F),
      equivalent F a b → classify F a = classify F b) :
    ∃! g : X ⟶ Y, (∀ i, U.f i ≫ g = f i) ∧ g ≫ q = p := by
  refine hilbert_glue_over U p q f ?_ mapBase
  intro i j
  letI := hilbert_overlap_reduced U i j
  refine hilbertPointEquality q _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc, mapBase, mapBase, ← Category.assoc,
      pullback.condition, Category.assoc]
  · intro F _ _ x
    rw [← Category.assoc, ← Category.assoc, localClass, localClass]
    apply invariant
    apply transition
    rw [Category.assoc, Category.assoc, pullback.condition]

end Q473Plus.Effect.Payload
