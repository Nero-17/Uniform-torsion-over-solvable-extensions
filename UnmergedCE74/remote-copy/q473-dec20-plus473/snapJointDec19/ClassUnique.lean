import HilbertReal24ClassOrbit
import HilbertLocal
import Q473Plus.Effect.CheckOrbit

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

theorem hilbert_class_unique
    {X E : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {F R : Type} [Field F] {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}
    (D : HilbertReal24Frames u U F R n r orbit)
    (one : R) (solve : Query R Empty → Bool)
    (correct : ∀ a, solve a = true ↔ Query.holds D.c a (Empty.elim : Empty → F))
    (valid : Query R (Fin n)) (P : PresentationCode R n)
    (ok : Query.checkOrbit solve one valid orbit P = true)
    (encode : (Spec (.of F) ⟶ X) → Fin P.1 → F)
    (inj : Function.Injective encode)
    (rel : ∀ i (x : Spec (.of F) ⟶ U.X i),
      Joint.relation P.2.2.2 D.c (D.read i x) (encode (x ≫ U.f i)))
    (i j : U.I₀) (a : Spec (.of F) ⟶ U.X i) (b : Spec (.of F) ⟶ U.X j)
    (h : Query.holds D.c orbit (Sum.elim (D.read i a) (D.read j b))) :
    a ≫ U.f i = b ≫ U.f j := by
  have check := (Query.orbitSentence_spec D.c one valid orbit P (Empty.elim : Empty → F)).mp
    ((correct _).mp ok)
  exact inj (check.single _ _ _ (check.transport _ _ _ (rel i a) h) (rel j b))

end Q473Plus.Effect.Payload
