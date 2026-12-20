import Q473Plus.Effect.CheckOrbit

namespace Q473Plus.Effect.Payload
open Atlas

theorem hilbert_class_sigma_onto
    {A B F R : Type} [Field F] {n : ℕ}
    (g : A → B) (c : R → F) (one : R) (solve : Query R Empty → Bool)
    (correct : ∀ a, solve a = true ↔ Query.holds c a (Empty.elim : Empty → F))
    (valid : Query R (Fin n)) (orbit : Query R (Fin n ⊕ Fin n))
    (P : PresentationCode R n) (ok : Query.checkOrbit solve one valid orbit P = true)
    (encode : A → Fin P.1 → F) (read : A → Fin n → F)
    (image : ∀ t : Fin P.1 → F, P.2.2.1.holds c t → ∃ x, encode x = t)
    (rel : ∀ x, Joint.relation P.2.2.2 c (read x) (encode x))
    (classify : ∀ y : B, ∃ z : Fin n → F, Query.holds c valid z ∧
      ∀ x : A, Query.holds c orbit (Sum.elim z (read x)) → g x = y) :
    Function.Surjective g := by
  have check := (Query.orbitSentence_spec c one valid orbit P (Empty.elim : Empty → F)).mp
    ((correct _).mp ok)
  intro y
  obtain ⟨z, hz, identify⟩ := classify y
  obtain ⟨t, ht⟩ := check.full z hz
  obtain ⟨x, hx⟩ := image t (check.target _ _ ht)
  have h := rel x
  rw [hx] at h
  exact ⟨x, identify x (check.fiber _ _ _ ht h)⟩

end Q473Plus.Effect.Payload
