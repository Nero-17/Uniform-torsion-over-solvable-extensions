import Q473Plus.Effect.StdConnectedModel
namespace Q473Plus.Effect.RankTables.StandardChart
open Polynomial
def componentBound (m : ℕ) := (4*m).factorial * embeddingRank m

theorem component_degree_total {ι : Type} [Fintype ι] (m : ℕ)
    (H : ι → Polynomial ℚ) (degree : ι → ℕ)
    (sum : ∑ i, H i = C (embeddingRank m : ℚ) * X^(4*m))
    (lead : ∀ i, (degree i : ℚ) = ((4*m).factorial : ℚ) * (H i).coeff (4*m)) :
    ∑ i, degree i = componentBound m := by
  have aux := congrArg (lcoeff ℚ (4*m)) sum
  simp only [map_sum, lcoeff_apply, coeff_C_mul, coeff_X_pow, ite_true, mul_one] at aux
  suffices (∑ i, (degree i : ℚ)) = ((4*m).factorial : ℚ) * (embeddingRank m : ℚ) by
    unfold componentBound
    exact_mod_cast this
  simp_rw [lead]
  rw [← Finset.mul_sum, aux]

def ComponentData.ofHilbert {X : Type} [TopologicalSpace X] {A : Type} [AddCommGroup A]
    [Fintype (ConnectedComponents X)] [AddCommGroup (ConnectedComponents X)]
    (m : ℕ) (p : A →+ ConnectedComponents X) (onto : Function.Surjective p)
    (H : ConnectedComponents X → Polynomial ℚ) (degree : ConnectedComponents X → ℕ)
    (positive : ∀ i, 0 < degree i)
    (sum : ∑ i, H i = C (embeddingRank m : ℚ) * Polynomial.X^(4*m))
    (lead : ∀ i, (degree i : ℚ) = ((4*m).factorial : ℚ) * (H i).coeff (4*m))
    (divisible : ConnectedSpace X → ∀ n : ℕ, 0 < n → Function.Surjective fun a : A => n • a) :
    ComponentData (componentBound m) X A where
  finite := inferInstance
  law := inferInstance
  map := p
  onto := onto
  degree := degree
  positive := positive
  total := (component_degree_total m H degree sum lead).le
  divisible := divisible
end Q473Plus.Effect.RankTables.StandardChart


