import NearbyAct34
namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model Q473.Limit Q473.Rank
variable {p d r : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ]
variable {V : Type} [CommRing V]

theorem nearby_column_linComb49 (j : ℤ_[p] →+* V) (β : Fin r → V)
    (A : σ → Matrix (Fin d) (Fin d) ℤ) (c : Fin r → Fin r → σ → ℤ_[p])
    (l : Fin r) :
    columnBlock j β (nearbyBlocks12 A c) l =
      linComb A (fun s => ∑ a, β a * j (c a l s)) := by
  ext i k
  simp only [columnBlock, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, nearbyBlocks12, linComb_apply, Function.comp_apply,
    RingHom.id_apply, map_sum, map_mul, map_intCast, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

#print axioms nearby_column_linComb49
end Q473Plus.Lie.Nearby
