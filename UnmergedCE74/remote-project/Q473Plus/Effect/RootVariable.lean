import Q473Plus.Effect.OrbitQuery
namespace Q473Plus.Effect.Atlas
open MvPolynomial
variable {k Ω I J : Type} [Field k] [Field Ω] [Algebra k Ω]

def Formula.rootPower (z : J) : ℕ → Formula ℕ J
  | 0 => .coeff 0
  | n+1 => .mul (rootPower z n) (.var z)

theorem Formula.eval_rootPower (c : ℕ → k) (hc : c 0 = 1) (z : J) (x : J → Ω) (j : ℕ) :
    aeval x ((rootPower z j).poly c) = x z ^ j := by
  induction j <;> simp_all [rootPower, poly, pow_succ]

def Formula.rootLift (f : I → J) (z : J) : Formula ℕ I → Formula ℕ J
  | .var i => .var (f i)
  | .coeff j => rootPower z j
  | .sub a b => .sub (rootLift f z a) (rootLift f z b)
  | .add a b => .add (rootLift f z a) (rootLift f z b)
  | .mul a b => .mul (rootLift f z a) (rootLift f z b)

theorem Formula.eval_rootLift (c : ℕ → k) (hc : c 0 = 1) (f : I → J) (z : J) (x : J → Ω)
    (p : Formula ℕ I) :
    aeval x ((rootLift f z p).poly c) =
      aeval (x ∘ f) (p.poly (fun j : ℕ => x z ^ j)) := by
  induction p <;> simp_all [rootLift, poly, eval_rootPower c hc]

def Test.rootLift (f : I → J) (z : J) : Test ℕ I → Test ℕ J
  | .zero p => .zero (p.rootLift f z)
  | .neg a => .neg (rootLift f z a)
  | .conj a b => .conj (rootLift f z a) (rootLift f z b)
  | .disj a b => .disj (rootLift f z a) (rootLift f z b)

theorem Test.holds_rootLift (c : ℕ → k) (hc : c 0 = 1) (f : I → J) (z : J) (x : J → Ω)
    (p : Test ℕ I) :
    (rootLift f z p).holds c x ↔ p.holds (fun j : ℕ => x z ^ j) (x ∘ f) := by
  induction p <;> simp_all [rootLift, holds, Formula.eval_rootLift c hc]

namespace Query
def rootLift : {I J : Type} → (I → J) → J → Query ℕ I → Query ℕ J
  | _, _, f, z, .atom t => .atom (t.rootLift f z)
  | _, _, f, z, .both a b => .both (rootLift f z a) (rootLift f z b)
  | _, _, f, z, .imp a b => .imp (rootLift f z a) (rootLift f z b)
  | _, _, f, z, .all n a => .all n (rootLift (Sum.map id f) (.inr z) a)
  | _, _, f, z, .some n a => .some n (rootLift (Sum.map id f) (.inr z) a)

theorem holds_rootLift (c : ℕ → k) (hc : c 0 = 1) (f : I → J) (z : J) (x : J → Ω)
    (q : Query ℕ I) :
    holds c (rootLift f z q) x ↔ holds (fun j : ℕ => x z ^ j) q (x ∘ f) := by
  induction q generalizing J with
  | atom t => exact Test.holds_rootLift c hc f z x t
  | imp a b ha hb => simp only [rootLift, holds, ha, hb]
  | both a b ha hb => simp only [rootLift, holds, ha, hb]
  | all n a h =>
    simp only [rootLift, holds, h]
    apply forall_congr'
    intro y
    have e : (Sum.elim y x) ∘ Sum.map id f = Sum.elim y (x ∘ f) := by
      funext i; cases i <;> rfl
    rw [e]
    rfl
  | some n a h =>
    simp only [rootLift, holds, h]
    apply exists_congr
    intro y
    have e : (Sum.elim y x) ∘ Sum.map id f = Sum.elim y (x ∘ f) := by
      funext i; cases i <;> rfl
    rw [e]
    rfl

def rootVariable (z : I) (q : Query ℕ Empty) : Query ℕ I := rootLift Empty.elim z q

theorem holds_rootVariable (c : ℕ → k) (hc : c 0 = 1) (z : I) (q : Query ℕ Empty) (x : I → Ω) :
    holds c (rootVariable z q) x ↔ holds (fun j : ℕ => x z ^ j) q (Empty.elim : Empty → Ω) := by
  rw [rootVariable, holds_rootLift c hc, show x ∘ (Empty.elim : Empty → I) = Empty.elim by
    funext i; exact i.elim]
end Query
end Q473Plus.Effect.Atlas
