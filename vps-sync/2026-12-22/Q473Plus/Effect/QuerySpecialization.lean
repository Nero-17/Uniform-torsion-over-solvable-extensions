import Q473Plus.Effect.QueryRecode
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R I J k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

def specialize (q : Query R (I ⊕ J)) : Query (R ⊕ I) J :=
  q.recode (fun r => .coeff (.inl r)) (Sum.elim (fun i => .coeff (.inr i)) Formula.var)

def realize (q : Query (R ⊕ I) J) (v : J → I) : Query R I :=
  q.recode (Sum.elim Formula.coeff Formula.var) (fun j => .var (v j))

def familyCoeff (c : R → k) (x : I → Ω) : R ⊕ I → Ω :=
  Sum.elim (algebraMap k Ω ∘ c) x

theorem specialize_spec (q : Query R (I ⊕ J)) (c : R → k) (x : I → Ω) (z : J → Ω) :
    holds (familyCoeff c x) (specialize q) z ↔ holds c q (Sum.elim x z) := by
  unfold specialize
  rw [recode_spec c _ _ _ z (by intro r; simp [Formula.poly,familyCoeff])]
  apply iff_of_eq
  apply congrArg (holds c q)
  funext j
  cases j <;> simp [Formula.poly,familyCoeff]

theorem realize_spec (q : Query (R ⊕ I) J) (v : J → I) (c : R → k) (x : I → Ω) :
    holds c (realize q v) x ↔ holds (familyCoeff c x) q (x ∘ v) := by
  unfold realize
  rw [recode_spec (familyCoeff c x) _ _ _ x (by
    intro i; cases i <;> simp [Formula.poly,familyCoeff])]
  simp [Formula.poly,Function.comp_def]
end Q473Plus.Effect.Atlas.Query
