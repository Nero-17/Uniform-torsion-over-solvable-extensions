import Q473Plus.Effect.ProductLine
import Q473Plus.Effect.ProjectionFields
import Q473Plus.Effect.InterpolationAdjoin
import Q473Plus.Effect.GeometricFibre
import Q473Plus.Effect.GeneralEquiv

namespace Q473Plus.Effect.Degree
open UniformBombieriLang.BirationalTypes Polynomial
variable {k K J : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [IsAlgClosed k] {e : ℕ}

def bigTensorSystem (k K : Type) [Field k] [Field K] [Algebra k K] (e : ℕ) : Prop :=
  ∃ (n m : Fin e → ℕ) (x : ∀ i, Fin (n i) → K) (c : Fin e → K),
    (∀ i, 0 < m i) ∧ productWord k m x c ≠ 0 ∧ regularProduct k m x c 1 ∧
    (∀ i j, regularProduct k m x c (x i j)) ∧
    Algebra.IsAlgebraic (IntermediateField.adjoin k
      (Set.range fun p : Σ i, Fin (n i) => x p.1 p.2)) K

set_option maxHeartbeats 800000 in
theorem fibre_tensor (f : Polynomial k) (hm : f.Monic) (hs : f.Separable)
    (hd : f.natDegree = e) (E : Set (MvPolynomial J k))
    (gt : ∀ y : algebraPoints E K, GeneralType k (IntermediateField.adjoin k (Set.range y.val)))
    (p : algebraFibre f E K) :
    bigTensorSystem k (IntermediateField.adjoin k
      (Set.range fun a : J × Fin e => (p.val a.1).coeff a.2.val)) e := by
  obtain ⟨r,hr,hf⟩ := split_roots f hm hs hd
  let y := rootValues f E r hf p
  let W := IntermediateField.adjoin k (Set.range fun a : J × Fin e => (p.val a.1).coeff a.2.val)
  have eq : W = IntermediateField.adjoin k
      (Set.range fun a : Fin e × J => (y a.1).val a.2) := by
    apply interpolation_adjoin r hr p.val
    intro j
    rw [← hd,← degree_eq_natDegree hm.ne_zero]
    exact p.property.1 j
  let v := fun i => (y i).val
  let F := fun i => IntermediateField.adjoin k (Set.range (projectionCoordinates v W eq i))
  have ht : ∀ i, GeneralType k (F i) := by
    intro i
    let e := ((F i).equivMap W.val).trans (IntermediateField.equivOfEq
      (projectionFields_map v W eq i))
    exact Atlas.general_type_equiv e.symm (gt (y i))
  exact product_line F ht (projectionFields_top v W eq)
end Q473Plus.Effect.Degree
