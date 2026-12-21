import ActiveExactNative27
namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query Extend19 Payload

private theorem restrictBoundNative30 {X : Type} (P A : X → Prop)
    (h : ∀ x, A x → P x) (n : ℕ)
    (hp : Finite {x // P x} ∧ Nat.card {x // P x} ≤ n) :
    Finite {x // A x} ∧ Nat.card {x // A x} ≤ n := by
  letI := hp.1
  let f : {x // A x} → {x // P x} := fun x => ⟨x.val,h x.val x.property⟩
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun z : {x // P x} => z.val) e)
  exact ⟨Finite.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans hp.2⟩
variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)]
    (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (w : WidthKey I D) (a : wideTables J w)
    (b q : EquationCode (baseIndex w ⊕ pointIndex J w))

theorem reverseUniformNative30 (n : ℕ) (parent : uniformTable98 J F cs f N w a n) :
    uniformTable98 J F cs f N w (a.1,q :: b :: a.2.1,a.2.2) n ∧
    uniformTable98 J F cs f N w (a.1,b :: a.2.1,q :: a.2.2) n ∧
    uniformTable98 J F cs f N w (a.1,a.2.1,b :: a.2.2) n := by
  refine ⟨fun y => restrictBoundNative30 _ _ ?_ n (parent y),
    fun y => restrictBoundNative30 _ _ ?_ n (parent y),
    fun y => restrictBoundNative30 _ _ ?_ n (parent y)⟩
  · exact fun x h => (widePartition68 J F cs f N w a b q y x).1.mpr (.inl h)
  · exact fun x h => (widePartition68 J F cs f N w a b q y x).1.mpr (.inr (.inl h))
  · exact fun x h => (widePartition68 J F cs f N w a b q y x).1.mpr (.inr (.inr h))

#print axioms reverseUniformNative30
end Q473Plus.Effect.FiniteProof.Leaf19

