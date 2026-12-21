import NearbyRestrict51
namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model Q473.Limit Q473.Rank

theorem nearby_sand52 {p d r n C : ℕ} [Fact p.Prime]
    {R V : Type} [CommRing R] [Algebra ℤ_[p] R] [CommRing V] [IsDomain V]
    (φ : R →+* V) (hp : (p : V) ≠ 0)
    (total : ∀ a b : R, a ∣ b ∨ b ∣ a)
    (localUnit : ∀ a : R, IsUnit (φ a) → IsUnit a)
    (β : Module.Basis (Fin r) ℤ_[p] R)
    (w : Fin d → R) (i : Fin d) (hi : w i = 1)
    (N : AddSubgroup (Fin r → Fin d → ZMod (p^n)))
    (mem : ∀ y, y ∈ N ↔ ∃ a : R, (fun j k =>
      PadicInt.toZModPow (p := p) n (β.equivFun (a * w k) j)) = y)
    (D : ℕ → Subgroup (Mat d p)ˣ)
    (stable : ∀ h, ∀ u ∈ D h, ∀ v ∈ nearbyPreimage11 N,
      (fun a => u.val *ᵥ v a) ∈ nearbyPreimage11 N)
    {σ : Type} [Fintype σ] (A : σ → Matrix (Fin d) (Fin d) ℤ)
    (iso : HasIsogenyData A (curriedLattice p (nearbyPreimage11 N)) n C) :
    let j := φ.comp (algebraMap ℤ_[p] R)
    ∃ c : Fin r → Fin r → σ → ℤ_[p],
      let F := columnBlock j (fun a => φ (β a)) (nearbyBlocks12 A c)
      (∀ l, F l = linComb A (fun s => ∑ a, φ (β a) * j (c a l s))) ∧
      (∀ l, ∃ u : Fin d → V, ∀ b k, (p : V)^n ∣ F l b k - φ (w b) * u k) ∧
      (∃ x : Fin r × Fin d → ℤ_[p], ∀ b,
        ∑ l, ∑ k, F l b k * j (x (l,k)) = (p : V)^(Nat.log p C) * φ (w b)) ∧
      (∀ h, ∀ u ∈ D h, ∀ x : Fin r × Fin d → ℤ_[p],
        padicLatticeEquiv p (Fin r × Fin d)
          (Function.uncurry (fun a => u.val *ᵥ act (nearbyBlocks12 A c) (Function.curry x) a))
          ∈ curriedLattice p (nearbyPreimage11 N)) := by
  intro j
  obtain ⟨π,t,α,c,_,right,ker,mark,comp,_,lower⟩ := nearby_iso_mark12 A N iso
  obtain ⟨upper,coord⟩ := nearby_marked_upper24 φ hp total localUnit β w i hi N mem
    π t ker mark A c α right comp
  obtain ⟨flatAct,cols⟩ := nearby_upper_columns34 (n := n) j (fun a => φ (β a))
    (fun b => φ (w b)) A c upper
  refine ⟨c, fun l => nearby_column_linComb49 j (fun a => φ (β a)) A c l, cols, ?_,
    fun h => nearby_restrict_image51 A c N (D h) (stable h) t α mark comp⟩
  let v : Fin r × Fin d → ℤ_[p] := fun z => β.equivFun (w z.2) z.1
  have hv : Function.curry v ∈ nearbyPreimage11 N := by
    change (fun a b => PadicInt.toZModPow (p := p) n (β.equivFun (w b) a)) ∈ N
    exact (mem _).mpr ⟨1, by simp⟩
  obtain ⟨x,hx⟩ := lower v hv
  refine ⟨x, fun b => ?_⟩
  have he := flatAct (Function.curry x) b
  rw [← nearby_integral_act12, hx] at he
  refine he.symm.trans ?_
  rw [← coord b]
  simp only [flat, Function.curry, v, Pi.smul_apply, smul_eq_mul, map_mul, map_pow,
    map_natCast, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact mul_left_comm _ _ _

#print axioms nearby_sand52
end Q473Plus.Lie.Nearby
