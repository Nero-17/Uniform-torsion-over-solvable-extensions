import ClassChecked
import Q473Hilbert1113
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

attribute [local instance] HilbertReal24ClassOrbit.add HilbertReal24ClassOrbit.modF

theorem hilbert_classification_from_scan1113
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
    (one : R) (solve : Query R Empty → Bool) (codes : ℕ → PresentationCode R n) (k i : ℕ)
    (correct : ∀ (F : Type) [Field F] [IsAlgClosed F] (_ : Spec (.of F) ⟶ Y) a,
      solve a = true ↔ Query.holds (data F).c a (Empty.elim : Empty → F))
    (hit : scanOrbit1113 solve one valid orbit codes k = Option.some i)
    (encode : ∀ (F : Type) [Field F] [IsAlgClosed F], (Spec (.of F) ⟶ X) → Fin (codes i).1 → F)
    (inj : ∀ (F : Type) [Field F] [IsAlgClosed F], Function.Injective (encode F))
    (image : ∀ (F : Type) [Field F] [IsAlgClosed F] (_ : Spec (.of F) ⟶ Y) (t : Fin (codes i).1 → F),
      (codes i).2.2.1.holds (data F).c t → ∃ y, encode F y = t)
    (rel : ∀ (F : Type) [Field F] [IsAlgClosed F] j (x : Spec (.of F) ⟶ U.X j),
      Joint.relation (codes i).2.2.2 (data F).c ((data F).read j x) (encode F (x ≫ U.f j))) :
    ∃! g : X ⟶ Y, (∀ i, U.f i ≫ g = f i) ∧ g ≫ q = p ∧
      ∀ (F : Type) [Field F] [IsAlgClosed F],
        Function.Bijective (fun x : Spec (.of F) ⟶ X => x ≫ g) := by
  have spec := scanOrbit1113_spec solve one valid orbit codes k
  rw [hit] at spec
  exact hilbert_classification_checked p q f mapBase data valid classes frames
    one solve (codes i) correct spec.2.1 encode inj image rel

end Q473Plus.Effect.Payload
