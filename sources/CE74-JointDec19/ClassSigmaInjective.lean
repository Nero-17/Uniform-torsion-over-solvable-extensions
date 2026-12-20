import HilbertGluedIso
import Q473Plus.Effect.CheckOrbit

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

variable {K F : Type} [Field K] [Field F] [Algebra K F] {X Y : Scheme.{0}}

noncomputable def sigmaMap (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    (g : X ⟶ Y) (hg : g ≫ q = p) (x : markedPoints p F) : markedPoints q F :=
  ⟨x.val ≫ g, by rw [Category.assoc, hg]; exact x.property⟩

theorem sigmaMap_injective {R : Type} {n : ℕ}
    (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    (g : X ⟶ Y) (hg : g ≫ q = p)
    (c : R → F) (one : R) (solve : Query R Empty → Bool)
    (correct : ∀ a, solve a = true ↔ Query.holds c a (Empty.elim : Empty → F))
    (valid : Query R (Fin n)) (orbit : Query R (Fin n ⊕ Fin n))
    (P : PresentationCode R n) (ok : Query.checkOrbit solve one valid orbit P = true)
    (encode : markedPoints p F → Fin P.1 → F) (inj : Function.Injective encode)
    (read : markedPoints p F → Fin n → F)
    (rel : ∀ x, Joint.relation P.2.2.2 c (read x) (encode x))
    (compare : ∀ x y : markedPoints p F, sigmaMap p q g hg x = sigmaMap p q g hg y →
      Query.holds c orbit (Sum.elim (read x) (read y))) :
    Function.Injective (sigmaMap (F := F) p q g hg) := by
  have check := (Query.orbitSentence_spec c one valid orbit P (Empty.elim : Empty → F)).mp
    ((correct _).mp ok)
  intro x y h
  exact inj (check.single _ _ _ (check.transport _ _ _ (rel x) (compare x y h)) (rel y))

end Q473Plus.Effect.Payload
