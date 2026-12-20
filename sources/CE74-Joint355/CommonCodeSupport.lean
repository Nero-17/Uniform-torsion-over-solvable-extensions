import CommonCodeSplit
namespace Q473Plus.Effect.FiniteProof.Extend19
variable {α β ι : Type} [DecidableEq (List (EquationCode (β ⊕ ι)))]
  (eqs neq : α → List (EquationCode (β ⊕ ι)))
  (allows : α → α → ℕ → Bool)

variable (F : α → Type) [∀ a, Field (F a)] (coeff : ∀ a, ℕ → F a)

def tablesAgree (a b : α) (f : F a →+* F b) : Prop :=
  (eqs b).map (decodeEquation (coeff b)) =
    ((eqs b).map (decodeEquation (coeff a))).map (MvPolynomial.map f) ∧
  (neq b).map (decodeEquation (coeff b)) =
    ((neq b).map (decodeEquation (coeff a))).map (MvPolynomial.map f)

theorem supportedSplit
    (embed : ∀ a b t, allows a b t = true →
      ∃ f : F a →+* F b, tablesAgree eqs neq F coeff a b f)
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
    rw [ef.1,ef.2,eb,nb,e]
    apply preserve
    exact ⟨by simp only [List.map_cons,List.forall_mem_cons]; exact ⟨hp,hx.1⟩,hx.2⟩
  · right
    have e : Sum.elim (g ∘ base) (g ∘ x) = coords g v := by
      funext j
      cases j <;> rfl
    rw [eg.1,eg.2,ec,nc,e]
    apply preserve
    exact ⟨hx.1,by simp only [List.map_cons,List.forall_mem_cons]; exact ⟨hp,hx.2⟩⟩
#print axioms supportedSplit
end Q473Plus.Effect.FiniteProof.Extend19
