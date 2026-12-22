import Q473Plus.Effect.OrbitQuery

namespace Q473Plus.Effect.Atlas
open MvPolynomial

variable {R I J : Type}

def Formula.substitute (f : I → Formula R J) : Formula R I → Formula R J
  | .coeff a => .coeff a
  | .var i => f i
  | .sub a b => .sub (a.substitute f) (b.substitute f)
  | .add a b => .add (a.substitute f) (b.substitute f)
  | .mul a b => .mul (a.substitute f) (b.substitute f)

def Test.substitute (f : I → Formula R J) : Test R I → Test R J
  | .zero p => .zero (p.substitute f)
  | .neg a => .neg (a.substitute f)
  | .conj a b => .conj (a.substitute f) (b.substitute f)
  | .disj a b => .disj (a.substitute f) (b.substitute f)

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

theorem Formula.eval_substitute (f : I → Formula R J) (c : R → k) (z : J → Ω) (p : Formula R I) :
    aeval z ((p.substitute f).poly c) = aeval (fun i => aeval z ((f i).poly c)) (p.poly c) := by
  induction p <;> simp_all [substitute, poly]

theorem Test.holds_substitute (f : I → Formula R J) (c : R → k) (z : J → Ω) (a : Test R I) :
    (a.substitute f).holds c z ↔ a.holds c (fun i => aeval z ((f i).poly c)) := by
  induction a <;> simp_all [substitute, holds, Formula.eval_substitute]


namespace Query

def underBinder (n : ℕ) (f : I → Formula R J) : Fin n ⊕ I → Formula R (Fin n ⊕ J) :=
  Sum.elim (fun a => .var (.inl a)) (fun i => (f i).relabel Sum.inr)

theorem underBinder_eval (n : ℕ) (c : R → k) (f : I → Formula R J)
    (x : J → Ω) (y : Fin n → Ω) :
    (fun i => aeval (Sum.elim y x) ((underBinder n f i).poly c)) =
      Sum.elim y (fun i => aeval x ((f i).poly c)) := by
  funext i
  cases i with
  | inl a => simp [underBinder, Formula.poly]
  | inr i => exact Formula.eval_relabel Sum.inr c (Sum.elim y x) (f i)

def substitute : {I J : Type} → (I → Formula R J) → Query R I → Query R J
  | _, _, f, .atom a => .atom (a.substitute f)
  | _, _, f, .imp a b => .imp (substitute f a) (substitute f b)
  | _, _, f, .both a b => .both (substitute f a) (substitute f b)
  | _, _, f, .all n a => .all n (substitute (underBinder n f) a)
  | _, _, f, .some n a => .some n (substitute (underBinder n f) a)

theorem holds_substitute {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    (c : R → k) (f : I → Formula R J) (q : Query R I) (x : J → Ω) :
    holds c (substitute f q) x ↔ holds c q (fun i => aeval x ((f i).poly c)) := by
  induction q generalizing J with
  | atom t => exact Test.holds_substitute f c x t
  | imp a b ha hb => simp only [substitute, holds, ha, hb]
  | both a b ha hb => simp only [substitute, holds, ha, hb]
  | all n a h =>
    simp only [substitute, holds, h, underBinder_eval]
  | some n a h =>
    simp only [substitute, holds, h, underBinder_eval]

end Query
end Q473Plus.Effect.Atlas
