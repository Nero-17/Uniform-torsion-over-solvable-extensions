import ClassBijective
import ClassUnique
import ClassRepresentatives

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

attribute [local instance] HilbertReal24ClassOrbit.add HilbertReal24ClassOrbit.modF

theorem hilbert_classification_checked
    {X E Y : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {R : Type} {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}
    {K : Type} [Field K] [IsReduced X]
    (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) [IsSeparated q]
    (f : ∀ i, U.X i ⟶ Y) (mapBase : ∀ i, f i ≫ q = U.f i ≫ p)
    (data : ∀ (F : Type) [Field F] [IsAlgClosed F], HilbertReal24Frames u U F R n r orbit)
    (valid : Query R (Fin n))
    (classes : ∀ (F : Type) [Field F] [IsAlgClosed F],
      HilbertReal24ClassOrbit (data F) f valid)
    (frames : ∀ (F : Type) [Field F] [IsAlgClosed F] (y : Spec (.of F) ⟶ Y),
      ∃ b, Query.holds (data F).c valid ((classes F).embed y b))
    (one : R) (solve : Query R Empty → Bool) (P : PresentationCode R n)
    (correct : ∀ (F : Type) [Field F] [IsAlgClosed F] (_ : Spec (.of F) ⟶ Y) a,
      solve a = true ↔ Query.holds (data F).c a (Empty.elim : Empty → F))
    (ok : Query.checkOrbit solve one valid orbit P = true)
    (encode : ∀ (F : Type) [Field F] [IsAlgClosed F], (Spec (.of F) ⟶ X) → Fin P.1 → F)
    (inj : ∀ (F : Type) [Field F] [IsAlgClosed F], Function.Injective (encode F))
    (image : ∀ (F : Type) [Field F] [IsAlgClosed F] (_ : Spec (.of F) ⟶ Y) (t : Fin P.1 → F),
      P.2.2.1.holds (data F).c t → ∃ y, encode F y = t)
    (rel : ∀ (F : Type) [Field F] [IsAlgClosed F] i (x : Spec (.of F) ⟶ U.X i),
      Joint.relation P.2.2.2 (data F).c ((data F).read i x) (encode F (x ≫ U.f i))) :
    ∃! g : X ⟶ Y, (∀ i, U.f i ≫ g = f i) ∧ g ≫ q = p ∧
      ∀ (F : Type) [Field F] [IsAlgClosed F],
        Function.Bijective (fun x : Spec (.of F) ⟶ X => x ≫ g) := by
  refine hilbert_classification_glued p q f mapBase data valid classes frames ?_ ?_
  · intro F _ _ z
    exact hilbert_class_representatives (data F) one solve
      (correct F ((classes F).point z)) valid P ok (encode F)
      (image F ((classes F).point z)) (rel F) z
  · intro F _ _ i j a b
    exact hilbert_class_unique (data F) one solve (correct F (a ≫ f i)) valid P ok
      (encode F) (inj F) (rel F) i j a b

end Q473Plus.Effect.Payload
