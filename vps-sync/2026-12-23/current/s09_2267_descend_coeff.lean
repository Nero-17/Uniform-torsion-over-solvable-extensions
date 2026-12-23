import Mathlib

namespace Q473.DescendCoeff

variable {K Ω I J : Type*} [Field K] [Field Ω] [Algebra K Ω]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def Compatible (c : I → I → I → K) (d : J → J → J → K) (P : Matrix J I Ω) : Prop :=
  ∀ (i j : I) (a : J),
    (∑ k, algebraMap K Ω (c i j k) * P a k) =
      ∑ u, ∑ v, P u i * P v j * algebraMap K Ω (d u v a)

private theorem reflect_inverse (E : IntermediateField K Ω)
    (A : Matrix J I E) (B : Matrix I J E)
    (h : A.map (fun x : E => (x : Ω)) * B.map (fun x : E => (x : Ω)) = 1) :
    A * B = 1 := by
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  have h' := congrArg (fun T : Matrix J J Ω => T i j) h
  by_cases hij : i = j <;>
    simpa only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, hij, eq_self, if_true,
      if_false, IntermediateField.coe_sum, IntermediateField.coe_mul,
      IntermediateField.coe_zero, IntermediateField.coe_one] using h'

theorem descend [Algebra.IsAlgebraic K Ω]
    (c : I → I → I → K) (d : J → J → J → K)
    (P : Matrix J I Ω) (Q : Matrix I J Ω)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hc : Compatible c d P) :
    ∃ (E : IntermediateField K Ω) (_ : FiniteDimensional K E)
      (P₀ : Matrix J I E) (Q₀ : Matrix I J E),
      P₀.map (fun x : E => (x : Ω)) = P ∧ Q₀.map (fun x : E => (x : Ω)) = Q ∧
      P₀ * Q₀ = 1 ∧ Q₀ * P₀ = 1 ∧ Compatible c d P₀ := by
  let S := Set.range (fun z : J × I => P z.1 z.2) ∪
    Set.range (fun z : I × J => Q z.1 z.2)
  have hS : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  letI : Finite S := hS.to_subtype
  let E := IntermediateField.adjoin K S
  have hE : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral)
  have hs : S ⊆ E := IntermediateField.subset_adjoin K S
  let P₀ : Matrix J I E := Matrix.of fun a i => ⟨P a i, hs (Or.inl ⟨(a,i), rfl⟩)⟩
  let Q₀ : Matrix I J E := Matrix.of fun i a => ⟨Q i a, hs (Or.inr ⟨(i,a), rfl⟩)⟩
  have hp : P₀.map (fun x : E => (x : Ω)) = P := by apply Matrix.ext; intro i j; rfl
  have hq : Q₀.map (fun x : E => (x : Ω)) = Q := by apply Matrix.ext; intro i j; rfl
  refine ⟨E, hE, P₀, Q₀, hp, hq, reflect_inverse E P₀ Q₀ ?_,
    reflect_inverse E Q₀ P₀ ?_, ?_⟩
  · rw [hp, hq, hPQ]
  · rw [hq, hp, hQP]
  · intro i j a
    apply Subtype.ext
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul,
      IntermediateField.coe_algebraMap_apply]
    exact hc i j a

end Q473.DescendCoeff
