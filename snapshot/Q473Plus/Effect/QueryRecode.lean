import Q473Plus.Effect.QuerySubst
namespace Q473Plus.Effect.Atlas
open MvPolynomial
variable {R S I J k L Ω : Type} [Field k] [Field L] [Field Ω] [Algebra k Ω] [Algebra L Ω]

def Formula.recode (p : R → Formula S J) (v : I → Formula S J) : Formula R I → Formula S J
  | .coeff a => p a
  | .var i => v i
  | .sub a b => .sub (a.recode p v) (b.recode p v)
  | .add a b => .add (a.recode p v) (b.recode p v)
  | .mul a b => .mul (a.recode p v) (b.recode p v)

def Test.recode (p : R → Formula S J) (v : I → Formula S J) : Test R I → Test S J
  | .zero a => .zero (a.recode p v)
  | .neg a => .neg (a.recode p v)
  | .conj a b => .conj (a.recode p v) (b.recode p v)
  | .disj a b => .disj (a.recode p v) (b.recode p v)

def Query.recode : {I J : Type} → (R → Formula S J) → (I → Formula S J) → Query R I → Query S J
  | _, _, p, v, .atom a => .atom (a.recode p v)
  | _, _, p, v, .imp a b => .imp (a.recode p v) (b.recode p v)
  | _, _, p, v, .both a b => .both (a.recode p v) (b.recode p v)
  | _, _, p, v, .all n a => .all n (a.recode (fun r => (p r).relabel Sum.inr) (Query.underBinder n v))
  | _, _, p, v, .some n a => .some n (a.recode (fun r => (p r).relabel Sum.inr) (Query.underBinder n v))

theorem Formula.recode_eval (c : R → k) (d : S → L) (p : R → Formula S J)
    (v : I → Formula S J) (x : J → Ω)
    (hp : ∀ r, aeval x ((p r).poly d) = algebraMap k Ω (c r)) (a : Formula R I) :
    aeval x ((a.recode p v).poly d) = aeval (fun i => aeval x ((v i).poly d)) (a.poly c) := by
  induction a <;> simp_all [recode,poly]

theorem Test.recode_spec (c : R → k) (d : S → L) (p : R → Formula S J)
    (v : I → Formula S J) (x : J → Ω)
    (hp : ∀ r, aeval x ((p r).poly d) = algebraMap k Ω (c r)) (a : Test R I) :
    (a.recode p v).holds d x ↔ a.holds c (fun i => aeval x ((v i).poly d)) := by
  induction a <;> simp_all [recode,holds,Formula.recode_eval c d p v x hp]

theorem Query.recode_spec (c : R → k) (d : S → L) (p : R → Formula S J)
    (v : I → Formula S J) (x : J → Ω)
    (hp : ∀ r, aeval x ((p r).poly d) = algebraMap k Ω (c r)) (q : Query R I) :
    holds d (q.recode p v) x ↔ holds c q (fun i => aeval x ((v i).poly d)) := by
  induction q generalizing J with
  | atom a => exact Test.recode_spec c d p v x hp a
  | imp a b ha hb => rw [recode,holds,holds,ha p v x hp,hb p v x hp]
  | both a b ha hb => rw [recode,holds,holds,ha p v x hp,hb p v x hp]
  | all n a h =>
    rw [recode,holds,holds]
    apply forall_congr'
    intro y
    rw [h _ _ _ (fun r => (Formula.eval_relabel Sum.inr d (Sum.elim y x) (p r)).trans (hp r)),
      underBinder_eval]
  | some n a h =>
    rw [recode,holds,holds]
    apply exists_congr
    intro y
    rw [h _ _ _ (fun r => (Formula.eval_relabel Sum.inr d (Sum.elim y x) (p r)).trans (hp r)),
      underBinder_eval]
end Q473Plus.Effect.Atlas
