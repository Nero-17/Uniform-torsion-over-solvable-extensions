import ActiveWideBound92
namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query Extend19 Payload
variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)]
    (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (w : WidthKey I D) (a : wideTables J w)
    (b q : EquationCode (baseIndex w ⊕ pointIndex J w))
    (y : baseIndex w → AlgebraicClosure (F a.1))
set_option maxHeartbeats 1600000

private noncomputable def boundEmbedding98 (X : Type) (n : ℕ)
    (h : Finite X ∧ Nat.card X ≤ n) : X ↪ Fin n := by
  letI : Finite X := h.1
  letI := Fintype.ofFinite X
  exact (Fintype.equivFin X).toEmbedding.trans
    (Fin.castLEEmb (by simpa only [Nat.card_eq_fintype_card] using h.2))

def uniformTable98 (t : wideTables J w) (n : ℕ) : Prop :=
  ∀ y : baseIndex w → AlgebraicClosure (F t.1),
    Finite {x // activeWide68 J F cs f N w t y x} ∧
      Nat.card {x // activeWide68 J F cs f N w t y x} ≤ n

theorem uniformPrefix98 (m n r : ℕ)
    (closed : uniformTable98 J F cs f N w (a.1,q :: b :: a.2.1,a.2.2) m)
    (inside : uniformTable98 J F cs f N w (a.1,b :: a.2.1,q :: a.2.2) n)
    (outside : uniformTable98 J F cs f N w (a.1,a.2.1,b :: a.2.2) r) :
    uniformTable98 J F cs f N w a ((m+n)+r) := by
  intro y
  exact widePrefixBound92 J F cs f N w a b q y m n r
    (boundEmbedding98 _ m (closed y)) (boundEmbedding98 _ n (inside y))
    (boundEmbedding98 _ r (outside y))

#print axioms uniformPrefix98
end Q473Plus.Effect.FiniteProof.Leaf19
