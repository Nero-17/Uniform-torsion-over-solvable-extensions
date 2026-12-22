import Q473Plus.Effect.SymbolicLocalFormula
namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial
variable {K : Type} [Field K] {n : ℕ}

abbrev HasPresentation (E : List (Formula K (Fin n))) : Prop :=
  ∃ (F : Type) (_ : CommRing F) (_ : IsReduced F) (_ : Algebra K F)
    (x : Fin n → F), relations x E

variable [Encodable K] [DecidableEq K]

def syntaxDecision (E : List (Formula K (Fin n))) (ok : HasPresentation E)
    (p q : Formula K (Fin n)) : {b : Bool // b = true ↔ ∃ c, zeroCheck E (.sub p q) c = true} := by
  let u := Formula.sub p q
  let C := (Fin E.length → Formula K (Fin n)) ⊕ MatrixCode K n
  let decode := fun k => (Encodable.decode (α := C) k).getD (.inl fun _ => .coeff 0)
  have onto : Function.Surjective decode := fun z => ⟨Encodable.encode z,by simp [decode]⟩
  let check : C → Bool := Sum.elim (zeroCheck E u) (matrixCheck E u)
  have hit : ∃ c, check c = true := by
    obtain ⟨F,ring,red,alg,x,rel⟩ := ok
    classical
    by_cases h : chartExpression x u = 0
    · have yes : ∃ c, zeroCheck E u c = true := by
        rw [zeroCheck_spec,← rel,RingHom.mem_ker]
        exact (expression_aeval x u).trans h
      obtain ⟨c,hc⟩ := yes
      exact ⟨.inl c,hc⟩
    · obtain ⟨c,hc⟩ := (matrixCheck_iff_reduced x E rel u).mpr h
      exact ⟨.inr c,hc⟩
  obtain ⟨c,hc⟩ := certificate decode onto check hit
  cases c with
  | inl a => exact ⟨true,iff_of_true rfl ⟨a,hc⟩⟩
  | inr a =>
    refine ⟨false,iff_of_false Bool.false_ne_true ?_⟩
    obtain ⟨F,ring,red,alg,x,rel⟩ := ok
    rw [zeroCheck_spec,← rel,RingHom.mem_ker]
    exact fun he => (matrixCheck_iff_reduced x E rel u).mp ⟨a,hc⟩
      ((expression_aeval x u).symm.trans he)

def syntaxEquality (E : List (Formula K (Fin n))) (ok : HasPresentation E)
    (p q : Formula K (Fin n)) : Bool := (syntaxDecision E ok p q).val

variable {F : Type} [CommRing F] [IsReduced F] [Algebra K F]

theorem syntaxEquality_eq (x : Fin n → F) (E : List (Formula K (Fin n))) (rel : relations x E)
    (ok : HasPresentation E) (p q : Formula K (Fin n)) :
    syntaxEquality E ok p q = (presentedEquality x E rel p q).val := by
  apply Bool.eq_iff_iff.mpr
  rw [syntaxEquality,(syntaxDecision E ok p q).property,(presentedEquality x E rel p q).property,
    zeroCheck_spec,← rel,RingHom.mem_ker]
  change aeval x ((Formula.sub p q).poly id) = 0 ↔ _
  rw [expression_aeval]
  exact sub_eq_zero

def syntaxLocal (E : List (Formula K (Fin n))) (ok : HasPresentation E)
    (P : Formula K (Fin n)) : Formula K (Fin n) :=
  localFormulaScan (fun p => syntaxEquality E ok p P) (by
    obtain ⟨F,ring,red,alg,x,rel⟩ := ok
    refine ⟨P,?_⟩
    rw [syntaxEquality_eq x E rel]
    exact (presentedEquality x E rel P P).property.mpr rfl)

theorem syntaxLocal_eq (x : Fin n → F) (E : List (Formula K (Fin n))) (rel : relations x E)
    (ok : HasPresentation E) (P : Formula K (Fin n)) :
    syntaxLocal E ok P = symbolicLocalFormula x E rel P := by
  have same (a b : Formula K (Fin n) → Bool) (ha : ∃ p, a p = true)
      (hb : ∃ p, b p = true) (e : a = b) :
      localFormulaScan a ha = localFormulaScan b hb := by
    subst b
    rfl
  unfold syntaxLocal symbolicLocalFormula
  apply same
  exact funext fun p => syntaxEquality_eq x E rel ok p P

end Q473Plus.Effect.Payload
