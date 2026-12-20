import Q473HilbertOrbitCandidateEmbedding
import HilbertRecognize

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

theorem hilbert_checked_candidates
    {X E : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}} [Fintype U.I₀]
    {F R : Type} [Field F] {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}
    {D : HilbertReal24Frames u U F R n r orbit} {valid : Query R (Fin n)}
    (C : HilbertReal24ClassOrbit D (fun i => U.f i) valid)
    {I : Type} (z : I → {z : Fin n → F // Query.holds D.c valid z})
    (distinct : ∀ a b, Query.holds D.c orbit (Sum.elim (z a).val (z b).val) → a = b)
    (chart : U.I₀ → Type) [∀ i, Fintype (chart i)]
    (pts : ∀ i, chart i → (Spec (.of F) ⟶ U.X i))
    (one : R) (solve : Query R Empty → Bool)
    (correct : ∀ a, solve a = true ↔ Query.holds D.c a (Empty.elim : Empty → F))
    (P : PresentationCode R n) (ok : Query.checkOrbit solve one valid orbit P = true)
    (coord : ∀ i, chart i → Fin P.1 → F)
    (rel : ∀ i t, Joint.relation P.2.2.2 D.c (D.read i (pts i t)) (coord i t))
    (target : ∀ (a : I) (y : Fin P.1 → F), P.2.2.1.holds D.c y →
      Joint.relation P.2.2.2 D.c (z a).val y → ∃ i t, coord i t = y) :
    (∃ pick : I ↪ (Σ i, chart i), ∀ a,
      pts (pick a).1 (pick a).2 ≫ U.f (pick a).1 = C.point (z a)) ∧
    Finite I ∧ Nat.card I ≤ ∑ i, Fintype.card (chart i) := by
  have check := (Query.orbitSentence_spec D.c one valid orbit P (Empty.elim : Empty → F)).mp
    ((correct _).mp ok)
  refine hilbertOrbitCandidateEmbedding C z distinct chart pts ?_
  intro a
  obtain ⟨y, hy⟩ := check.full (z a).val (z a).property
  obtain ⟨i,t,ht⟩ := target a y (check.target _ _ hy) hy
  subst y
  exact ⟨i,t,check.fiber _ _ _ (rel i t) hy⟩

#print axioms hilbert_checked_candidates
end Q473Plus.Effect.Payload

