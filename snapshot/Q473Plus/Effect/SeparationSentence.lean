import Q473Plus.Effect.ConeQuery
import Q473Plus.Effect.QueryBlock
import Q473Plus.Effect.TupleTransform
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω I : Type} [Field k] [Field Ω] [Algebra k Ω] {r p m t l : ℕ}

def sameCone (a b : Fin p → I) (q : Query R (Fin p ⊕ Fin t × Fin r)) : Query R I :=
  let u := rename (Sum.elim (Sum.inr ∘ a) Sum.inl) q
  let v := rename (Sum.elim (Sum.inr ∘ b) Sum.inl) q
  allTuple t r (.both (.imp u v) (.imp v u))

theorem sameCone_spec [IsAlgClosed Ω] (c : R → k) (one : R)
    (a b : Fin p → I) (f : Fin l → Formula (R ⊕ Fin p) (Fin t × Fin r)) (x : I → Ω) :
    holds c (sameCone a b (coneQuery one f)) x ↔
      coneIdeal c f (x ∘ a) = coneIdeal c f (x ∘ b) := by
  rw [sameCone,allTuple_spec]
  have e (z : Fin t × Fin r → Ω) (d : Fin p → I) :
      Sum.elim z x ∘ Sum.elim (Sum.inr ∘ d) Sum.inl = Sum.elim (x ∘ d) z := by
    funext i; cases i <;> rfl
  simp only [holds,holds_rename,e,coneQuery_spec,iff_iff_implies_and_implies.symm]
  constructor
  · intro h
    exact ideal_eq_of_points (Ω := Ω) (coneIdeal_radical _ _ _) (coneIdeal_radical _ _ _)
      (Set.ext h)
  · intro h z
    rw [h]

def separationSentence (one : R) (valid : Query R (Fin p)) (slots : Fin m → Fin r → Fin p)
    (variety : Query R (Fin p ⊕ Fin 1 × Fin r)) (graph : Query R (Fin p ⊕ Fin 3 × Fin r)) :
    Query R Empty :=
  let a : Fin p → Fin p ⊕ Fin p ⊕ Empty := Sum.inr ∘ Sum.inl
  let b : Fin p → Fin p ⊕ Fin p ⊕ Empty := Sum.inl
  two p p (.imp (rename a valid) (.imp (rename b valid) (.imp (sameCone a b variety)
    (.imp (sameCone a b graph) (.imp (eachQuery one fun i => equal one (a ∘ slots i) (b ∘ slots i))
      (equal one a b))))))

theorem separationSentence_spec [IsAlgClosed Ω] {s : ℕ} (c : R → k) (one : R)
    (valid : Query R (Fin p)) (slots : Fin m → Fin r → Fin p)
    (f : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r))
    (g : Fin s → Formula (R ⊕ Fin p) (Fin 3 × Fin r)) :
    holds c (separationSentence one valid slots (coneQuery one f) (coneQuery one g))
      (Empty.elim : Empty → Ω) ↔
    ∀ u y : Fin p → Ω, holds c valid u → holds c valid y → coneIdeal c f u = coneIdeal c f y →
      coneIdeal c g u = coneIdeal c g y → (∀ i, u ∘ slots i = y ∘ slots i) → u = y := by
  simp only [separationSentence,holds_two,holds,holds_rename,sameCone_spec,eachQuery_spec,
    holds_equal,Function.comp_def,Sum.elim_inl,Sum.elim_inr]
end Q473Plus.Effect.Atlas.Query
