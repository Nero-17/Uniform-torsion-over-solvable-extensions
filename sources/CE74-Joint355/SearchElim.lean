import SearchBlock
namespace Q473Plus.Effect.FiniteProof
open Atlas
variable {R I F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
  (one : R) (step : ∀ {J : Type}, Basic R (Option J) → Test R J)
def eliminate : {J : Type} → Query R J → Test R J
  | _, .atom a => a
  | _, .imp a b => .disj (.neg (eliminate a)) (eliminate b)
  | _, .both a b => .conj (eliminate a) (eliminate b)
  | _, .all n a => .neg (projectBlock one step n (.neg (eliminate a)))
  | _, .some n a => projectBlock one step n (eliminate a)

variable (c : R → F) (hone : c one = 1)
  (ok : ∀ {J : Type} (b : Basic R (Option J)) (x : J → Ω),
    (step b).holds c x ↔ ∃ y : Ω, b.holds c (fun i => Option.elim i y x))
include hone ok in
theorem eliminate_spec (a : Query R I) (x : I → Ω) :
    (eliminate one step a).holds c x ↔ Query.holds c a x := by
  classical
  induction a with
  | atom a => rfl
  | imp a b ha hb => simp only [eliminate,Test.holds,Query.holds,ha,hb]; tauto
  | both a b ha hb => simp only [eliminate,Test.holds,Query.holds,ha,hb]
  | all n a ha =>
    simp only [eliminate,Test.holds,Query.holds,projectBlock_spec one step c hone ok,ha,
      not_exists,not_not]
  | some n a ha =>
    simp only [eliminate,Query.holds,projectBlock_spec one step c hone ok,ha]

def decideTest (z : Formula R Empty → Bool) : Test R Empty → Bool
  | .zero p => z p
  | .neg a => !(decideTest z a)
  | .conj a b => decideTest z a && decideTest z b
  | .disj a b => decideTest z a || decideTest z b

theorem decideTest_spec (z : Formula R Empty → Bool)
    (hz : ∀ p, z p = true ↔ MvPolynomial.aeval (Empty.elim : Empty → Ω) (p.poly c) = 0)
    (t : Test R Empty) : decideTest z t = true ↔ t.holds c (Empty.elim : Empty → Ω) := by
  induction t with
  | zero p => exact hz p
  | neg a ha => simp [decideTest,Test.holds,← ha]
  | conj a b ha hb => simp [decideTest,Test.holds,ha,hb]
  | disj a b ha hb => simp [decideTest,Test.holds,ha,hb]
#print axioms eliminate_spec
#print axioms decideTest_spec
end Q473Plus.Effect.FiniteProof
