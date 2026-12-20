import HilbertReal24ClassOrbit
import HilbertLocal
import Q473Plus.Effect.CheckOrbit

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

theorem hilbert_class_representatives
    {X E : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {F R : Type} [Field F] {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}
    (D : HilbertReal24Frames u U F R n r orbit)
    (one : R) (solve : Query R Empty → Bool)
    (correct : ∀ a, solve a = true ↔ Query.holds D.c a (Empty.elim : Empty → F))
    (valid : Query R (Fin n)) (P : PresentationCode R n)
    (ok : Query.checkOrbit solve one valid orbit P = true)
    (encode : (Spec (.of F) ⟶ X) → Fin P.1 → F)
    (image : ∀ t : Fin P.1 → F, P.2.2.1.holds D.c t → ∃ y, encode y = t)
    (rel : ∀ i (x : Spec (.of F) ⟶ U.X i),
      Joint.relation P.2.2.2 D.c (D.read i x) (encode (x ≫ U.f i)))
    (z : {z : Fin n → F // Query.holds D.c valid z}) :
    ∃ (i : U.I₀) (x : Spec (.of F) ⟶ U.X i),
      Query.holds D.c orbit (Sum.elim z.val (D.read i x)) := by
  have check := (Query.orbitSentence_spec D.c one valid orbit P (Empty.elim : Empty → F)).mp
    ((correct _).mp ok)
  obtain ⟨t, ht⟩ := check.full z.val z.property
  obtain ⟨y, hy⟩ := image t (check.target _ _ ht)
  obtain ⟨i, x, hx⟩ := hilbert_lift_field_point U y
  have h := rel i x
  rw [hx, hy] at h
  exact ⟨i, x, check.fiber _ _ _ ht h⟩

end Q473Plus.Effect.Payload
