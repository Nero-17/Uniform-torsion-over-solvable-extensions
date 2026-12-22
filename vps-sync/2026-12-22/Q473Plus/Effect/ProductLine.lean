import Q473Plus.Effect.ValuativeTensor
import Q473Plus.Effect.ProductTensorScalar
import Q473Plus.Effect.ProductRatios

namespace Q473Plus.Effect.Degree
open UniformBombieriLang.BirationalTypes PiTensorProduct TensorProduct

variable {k K I : Type} [Field k] [Field K] [Algebra k K] [Fintype I]
    {n : I → ℕ}

noncomputable def productWord (k : Type) [Field k] [Algebra k K] (m : I → ℕ)
    (x : ∀ i, Fin (n i) → K) (c : I → K) :=
  PiTensorProduct.tprod K (fun i => c i • tensorWord k (m i) (x i))

def regularProduct (k : Type) [Field k] [Algebra k K] (m : I → ℕ)
    (x : ∀ i, Fin (n i) → K) (c : I → K) (z : K) : Prop :=
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ t : k, algebraMap k K t ∈ O) →
    ∃ (a : I → O) (u : ∀ i, Fin (n i) → O),
      z • productWord k m x c = productWord k m (fun i j => (u i j : K)) (fun i => (a i : K))

theorem product_regular (m : I → ℕ) (x : ∀ i, Fin (n i) → K) (c : I → K) (z : K)
    (d : I → K) (hd : ∀ i, regularTensor k (m i) (x i) (d i))
    (eq : z • productWord k m x c = productWord k m x d) :
    regularProduct k m x c z := by
  intro O hO hc
  choose a u h using fun i => hd i O hO hc
  refine ⟨a,u,?_⟩
  rw [eq]
  unfold productWord
  exact congrArg (PiTensorProduct.tprod K) (funext h)

set_option maxHeartbeats 1200000 in
theorem product_line [CharZero k] (F : I → IntermediateField k K)
    (gt : ∀ i, GeneralType k (F i)) (all : iSup F = ⊤) :
    ∃ (n m : I → ℕ) (x : ∀ i, Fin (n i) → K) (c : I → K),
      (∀ i, 0 < m i) ∧ productWord k m x c ≠ 0 ∧ regularProduct k m x c 1 ∧
      (∀ i j, regularProduct k m x c (x i j)) ∧
      Algebra.IsAlgebraic (IntermediateField.adjoin k
        (Set.range fun p : Σ i, Fin (n i) => x p.1 p.2)) K := by
  classical
  choose n m z c hz hm hn h0 h1 using fun i => projection_system (F i) (gt i)
  let x := fun i j => (z i j : K)
  refine ⟨n,m,x,c,hm,product_tensor_ne _ hn,?_,?_,product_ratios F n z hz all⟩
  · exact product_regular m x c 1 c h0 (one_smul _ _)
  · intro i j
    refine product_regular m x c (x i j) (fun l => if l = i then c l * x i j else c l)
      ?_ (product_tensor_scalar (fun l => tensorWord k (m l) (x l)) c i (x i j))
    intro l
    by_cases h : l = i
    · subst l; rw [if_pos rfl]; exact h1 i j
    · rw [if_neg h]; exact h0 l
end Q473Plus.Effect.Degree
