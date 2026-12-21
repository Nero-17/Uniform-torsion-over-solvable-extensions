import ActiveUniform98

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query Extend19 Payload

private theorem partitionCardNative27 {X : Type} (P A B C : X → Prop)
    (part : ∀ x, (P x ↔ A x ∨ B x ∨ C x) ∧ ¬ (A x ∧ B x) ∧
      ¬ (A x ∧ C x) ∧ ¬ (B x ∧ C x))
    (fa : Finite {x // A x}) (fb : Finite {x // B x}) (fc : Finite {x // C x}) :
    Nat.card {x // P x} =
      Nat.card {x // A x} + Nat.card {x // B x} + Nat.card {x // C x} := by
  classical
  let f : ({x // A x} ⊕ {x // B x}) ⊕ {x // C x} → {x // P x}
    | .inl (.inl x) => ⟨x.val, (part x.val).1.mpr (.inl x.property)⟩
    | .inl (.inr x) => ⟨x.val, (part x.val).1.mpr (.inr (.inl x.property))⟩
    | .inr x => ⟨x.val, (part x.val).1.mpr (.inr (.inr x.property))⟩
  have inj : Function.Injective f := by
    rintro ((⟨x,hx⟩|⟨x,hx⟩)|⟨x,hx⟩) ((⟨y,hy⟩|⟨y,hy⟩)|⟨y,hy⟩) e
    all_goals
      have h : x = y := congrArg Subtype.val e
      subst y
      first
      | rfl
      | exact False.elim ((part x).2.1 ⟨hx,hy⟩)
      | exact False.elim ((part x).2.1 ⟨hy,hx⟩)
      | exact False.elim ((part x).2.2.1 ⟨hx,hy⟩)
      | exact False.elim ((part x).2.2.1 ⟨hy,hx⟩)
      | exact False.elim ((part x).2.2.2 ⟨hx,hy⟩)
      | exact False.elim ((part x).2.2.2 ⟨hy,hx⟩)
  have surj : Function.Surjective f := by
    rintro ⟨x,hx⟩
    rcases (part x).1.mp hx with h | h | h
    · exact ⟨.inl (.inl ⟨x,h⟩),rfl⟩
    · exact ⟨.inl (.inr ⟨x,h⟩),rfl⟩
    · exact ⟨.inr ⟨x,h⟩,rfl⟩
  letI := fa
  letI := fb
  letI := fc
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩), Nat.card_sum, Nat.card_sum]

variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)]
    (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (w : WidthKey I D) (a : wideTables J w)
    (b q : EquationCode (baseIndex w ⊕ pointIndex J w))
    (y : baseIndex w → AlgebraicClosure (F a.1))

theorem activeExactNative27 (m n r : ℕ)
    (closed : uniformTable98 J F cs f N w (a.1,q :: b :: a.2.1,a.2.2) m)
    (inside : uniformTable98 J F cs f N w (a.1,b :: a.2.1,q :: a.2.2) n)
    (outside : uniformTable98 J F cs f N w (a.1,a.2.1,b :: a.2.2) r) :
    uniformTable98 J F cs f N w a (m+n+r) ∧
    Nat.card {x // activeWide68 J F cs f N w a y x} =
      Nat.card {x // activeWide68 J F cs f N w (a.1,q :: b :: a.2.1,a.2.2) y x} +
      Nat.card {x // activeWide68 J F cs f N w (a.1,b :: a.2.1,q :: a.2.2) y x} +
      Nat.card {x // activeWide68 J F cs f N w (a.1,a.2.1,b :: a.2.2) y x} := by
  exact ⟨uniformPrefix98 J F cs f N w a b q m n r closed inside outside,
    partitionCardNative27 _ _ _ _ (widePartition68 J F cs f N w a b q y)
      (closed y).1 (inside y).1 (outside y).1⟩

#print axioms activeExactNative27
end Q473Plus.Effect.FiniteProof.Leaf19
