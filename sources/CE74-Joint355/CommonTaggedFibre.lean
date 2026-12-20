import SearchExtend19Tagged
import CommonPrepareSteps
namespace Q473Plus.Effect.FiniteProof.Extend19
variable {α β ι : Type} (F : α → Type) [∀ a, Field (F a)]
  (eqs neq : ∀ a, List (MvPolynomial (β ⊕ ι) (F a)))

def fibreOccurs (a : α) (n : ℕ) : Prop :=
  ∃ (base : β → F a) (s : Finset (ι → F a)), n = s.card ∧
    ∀ x ∈ s, satisfies (eqs a) (neq a) (Sum.elim base x)

theorem fibreExtension (a b : α) (f : F a →+* F b)
    (he : eqs b = (eqs a).map (MvPolynomial.map f))
    (hn : neq b = (neq a).map (MvPolynomial.map f))
    (n : ℕ) (h : fibreOccurs F eqs neq a n) :
    sampleCheck (fibreOccurs F eqs neq) n (.extend b) := by
  obtain ⟨base,s,rfl,hs⟩ := h
  change fibreOccurs F eqs neq b s.card
  refine ⟨f ∘ base,s.map (coords f),(Finset.card_map _).symm,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
  have e : Sum.elim (f ∘ base) (coords f x) = coords f (Sum.elim base x) := by
    funext i
    cases i <;> rfl
  rw [he,hn,e]
  exact preserve f _ _ _ (hs x hx)

theorem fibreCover {a b c : α} (toLeft : F a →+* F b) (toRight : F a →+* F c)
    (cover : ∀ base : β → F a, ∀ x : ι → F a,
      satisfies (eqs a) (neq a) (Sum.elim base x) →
      satisfies (eqs b) (neq b) (Sum.elim (toLeft ∘ base) (toLeft ∘ x)) ∨
      satisfies (eqs c) (neq c) (Sum.elim (toRight ∘ base) (toRight ∘ x)))
    (n : ℕ) (h : fibreOccurs F eqs neq a n) :
    sampleCheck (fibreOccurs F eqs neq) n (.split b c) := by
  classical
  obtain ⟨base,s,rfl,hs⟩ := h
  let P := fun x : ι → F a =>
    satisfies (eqs b) (neq b) (Sum.elim (toLeft ∘ base) (toLeft ∘ x))
  refine ⟨(s.filter P).card,(s.filter (fun x => ¬P x)).card,Or.inr ?_,Or.inr ?_,?_⟩
  · refine ⟨toLeft ∘ base,(s.filter P).map (coords toLeft),(Finset.card_map _).symm,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    exact (Finset.mem_filter.mp hx).2
  · refine ⟨toRight ∘ base,(s.filter (fun x => ¬P x)).map (coords toRight),
      (Finset.card_map _).symm,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨mem,no⟩ := Finset.mem_filter.mp hx
    exact (cover base x (hs x mem)).resolve_left no
  · exact (Finset.card_filter_add_card_filter_not (s := s) P).symm.le
#print axioms fibreExtension
#print axioms fibreCover
end Q473Plus.Effect.FiniteProof.Extend19
