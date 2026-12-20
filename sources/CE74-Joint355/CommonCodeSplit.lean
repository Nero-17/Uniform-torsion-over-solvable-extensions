import CommonCodeExtend
namespace Q473Plus.Effect.FiniteProof.Extend19
variable {α β ι : Type} [DecidableEq β] [DecidableEq ι]
  (eqs neq : α → List (EquationCode (β ⊕ ι)))
  (allows : α → α → ℕ → Bool)

def testPartition (eqs neq : α → List (EquationCode (β ⊕ ι))) (allows : α → α → ℕ → Bool) [DecidableEq (List (EquationCode (β ⊕ ι)))] (a b c : α) (t u : ℕ) (p : EquationCode (β ⊕ ι)) : Bool :=
  allows a b t && allows a c u &&
    decide (eqs b = p :: eqs a ∧ neq b = neq a ∧ eqs c = eqs a ∧ neq c = p :: neq a)

variable (F : α → Type) [∀ a, Field (F a)] (coeff : ∀ a, ℕ → F a)

theorem testPartitionSafe [DecidableEq (List (EquationCode (β ⊕ ι)))]
    (embed : ∀ a b t, allows a b t = true →
      ∃ f : F a →+* F b, ∀ i, coeff b i = f (coeff a i))
    (a b c : α) (t u : ℕ) (p : EquationCode (β ⊕ ι))
    (ok : testPartition eqs neq allows a b c t u p = true)
    (k : ℕ) (h : codedOccurs eqs neq F coeff a k) :
    sampleCheck (codedOccurs eqs neq F coeff) k (.split b c) := by
  obtain ⟨pair,codes⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp pair
  obtain ⟨eb,nb,ec,nc⟩ := of_decide_eq_true codes
  obtain ⟨f,ef⟩ := embed a b t left
  obtain ⟨g,eg⟩ := embed a c u right
  refine fibreCover F (fun a => (eqs a).map (decodeEquation (coeff a)))
    (fun a => (neq a).map (decodeEquation (coeff a))) f g ?_ k h
  intro base x hx
  let v := Sum.elim base x
  by_cases hp : MvPolynomial.eval v (decodeEquation (coeff a) p) = 0
  · left
    have e : Sum.elim (f ∘ base) (f ∘ x) = coords f v := by
      funext j
      cases j <;> rfl
    rw [eb,nb,funext ef,decodedTable,decodedTable,e]
    apply preserve
    exact ⟨by simp only [List.map_cons,List.forall_mem_cons]; exact ⟨hp,hx.1⟩,hx.2⟩
  · right
    have e : Sum.elim (g ∘ base) (g ∘ x) = coords g v := by
      funext j
      cases j <;> rfl
    rw [ec,nc,funext eg,decodedTable,decodedTable,e]
    apply preserve
    exact ⟨hx.1,by simp only [List.map_cons,List.forall_mem_cons]; exact ⟨hp,hx.2⟩⟩
#print axioms testPartitionSafe
end Q473Plus.Effect.FiniteProof.Extend19
