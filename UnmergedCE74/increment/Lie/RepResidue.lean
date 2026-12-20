import ResidueLift

namespace Q473Plus.Lie.Grid.Model
open Greenberg Matrix

theorem greenberg_rep_residue {r d p n c : ℕ} [Fact p.Prime]
    (rank : r ≤ d^2) (hn : 2 ≤ n)
    (x : RepVar r d → ZMod (p ^ (greenbergRepBound d * (n+c))))
    (hx : ∀ f ∈ repSystem r d (d^2), PadicInt.toZModPow (greenbergRepBound d * (n+c))
      (valueAt (fun i => ((x i).val : ℤ_[p])) f) = 0) :
    ∃ z : RepVar r d → ℤ_[p],
      (∀ i, PadicInt.toZModPow (n+c) (z i) = ((x i).val : ZMod (p^(n+c)))) ∧
      (∀ u v, repLin (matrices z) (op (evRep z) repB u v) =
        repLin (matrices z) u * repLin (matrices z) v -
        repLin (matrices z) v * repLin (matrices z) u) ∧
      ∀ y ∈ layer (op (evRep z) repB) ⊤ (d^2), repLin (matrices z) y *ᵥ vectorAt z = 0 := by
  let F := repSystem r d (d^2)
  have bound : greenbergPrecision F ≤ greenbergRepBound d :=
    treeRepBound_le (fun k => generic_minors (RepVar k d)) rank
  have sol : ∀ f ∈ F, (p : ℤ_[p])^(greenbergPrecision F * (n+c)) ∣
      valueAt (fun i => ((x i).val : ℤ_[p])) f := by
    intro f hf
    refine (pow_dvd_pow _ (Nat.mul_le_mul_right (n+c) bound)).trans ?_
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    exact hx f hf
  obtain ⟨z,hz,eq⟩ := (greenbergPrecision_spec F).2 p (n+c) (by omega) _ sol
  refine ⟨z,?_,rep_zero z (d^2) eq⟩
  intro i
  have hi := hz i
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, sub_eq_zero, map_natCast] at hi
  exact hi

end Q473Plus.Lie.Grid.Model
