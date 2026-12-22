import Q473Plus.Effect.HeightRecipe
import SearchEffective23Min

namespace Q473Plus.Effect.FiniteProof
open Atlas SearchEffective23Min

variable {K R : Type} [Field K] [CommRing R] [Algebra K R] [Encodable K]
  [DecidableEq R] {n : ℕ}

def formulaAt (k : ℕ) : Formula K (Fin n) :=
  (Encodable.decode (α := Formula K (Fin n)) k).getD (.coeff 0)

def localTest (x : Fin n → R) (y : R) (k : ℕ) : Bool :=
  decide (chartExpression x (formulaAt (K := K) k) = y)

theorem localFirst (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (y : R) :
    ∃ k, k ∈ first (fun _ => localTest (K := K) x y) 0 ∧
      (localFormula x full y).val = formulaAt k := by
  have hit : ∃ k, localTest (K := K) x y k = true := by
    obtain ⟨k,hk⟩ := chartEnum_onto x full y
    exact ⟨k, decide_eq_true hk⟩
  let s := scan (localTest (K := K) x y) hit 0 (Nat.zero_le _)
  refine ⟨s.val, ?_, rfl⟩
  apply (specification _ _ _).mpr
  refine ⟨s.property.1, ?_⟩
  intro j hj
  rw [s.property.2] at hj
  exact Bool.eq_false_iff.mpr (Nat.find_min hit hj)

theorem localFamilyRecursive (x : ℕ → Fin n → R) (y : ℕ → R)
    (full : ∀ a, Algebra.adjoin K (Set.range (x a)) = ⊤)
    (effective : Computable₂ (fun a => localTest (K := K) (x a) (y a))) :
    ∃ f : ℕ → Part ℕ, Partrec f ∧
      ∀ a, ∃ k, k ∈ f a ∧ (localFormula (x a) (full a) (y a)).val = formulaAt k := by
  refine ⟨_, recursive effective, ?_⟩
  intro a
  exact localFirst (x a) (full a) (y a)

#print axioms localFamilyRecursive
end Q473Plus.Effect.FiniteProof
