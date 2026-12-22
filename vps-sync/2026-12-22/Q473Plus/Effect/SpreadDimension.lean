import Q473Plus.Effect.GenericNormalization
import Q473Plus.Effect.ScaledDimension
import Q473Plus.Effect.AdjoinSpread
import Q473Plus.Effect.EmptyGeneric

namespace Q473Plus.Effect
theorem indexed_generators (A S : Type) [CommRing A] [CommRing S] [Algebra A S] [Algebra.FiniteType A S] :
    ∃ (m : ℕ) (g : Fin m → S), Algebra.adjoin A (Set.range g) = ⊤ := by
  classical
  obtain ⟨t,ht⟩ := Algebra.FiniteType.out (R := A) (A := S)
  let e := (Fintype.equivFin ↥t).symm
  refine ⟨_,fun i => (e i).val,?_⟩
  have eq : Set.range (fun i => (e i).val) = (t : Set S) := by
    ext s
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    · intro hs
      obtain ⟨i,hi⟩ := e.surjective ⟨s,hs⟩
      exact ⟨i,congrArg Subtype.val hi⟩
  rw [eq]
  exact ht
#print axioms indexed_generators
end Q473Plus.Effect
namespace Q473Plus.Effect
open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
set_option maxHeartbeats 1200000
theorem spread_dimension (A K S : Type) [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] [CommRing S]
    [Algebra A S] [Algebra.FiniteType A S] :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type) [Field k] [Algebra A k], algebraMap A k a ≠ 0 →
      ringKrullDim (k ⊗[A] S) ≤ ringKrullDim (S ⊗[A] K) := by
  rcases subsingleton_or_nontrivial (S ⊗[A] K) with empty | active
  · obtain ⟨a,ha,_,all⟩ := RelativeConstants.spread_empty_generic A K S empty
    refine ⟨a,ha,fun k _ _ hk => ?_⟩
    rw [(all k hk).2]
    exact bot_le
  obtain ⟨d,y,dim,integral⟩ := generic_normalization (A := A) (S := S) K
  obtain ⟨m,g,gen⟩ := indexed_generators A S
  obtain ⟨a,ha,e⟩ := spread_adjoin_generators (A := A) (K := K) y g
    (fun i => integral.isIntegral _)
  refine ⟨a,ha,fun k _ _ hk => ?_⟩
  rw [dim]
  exact ringKrullDim_tensor_le_of_scaled_generators k y g gen a hk e
#print axioms spread_dimension
end Q473Plus.Effect
