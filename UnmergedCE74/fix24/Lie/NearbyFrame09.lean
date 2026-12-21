import NearbyBetti08

namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model Q473.Limit Q473.Rank
variable {p d r n : ℕ} [Fact p.Prime]
    {R V : Type} [CommRing R] [Algebra ℤ_[p] R] [CommRing V] [IsDomain V]

theorem nearby_reflect_pow09 (φ : R →+* V) (hp : (p : V) ≠ 0)
    (total : ∀ a b : R, a ∣ b ∨ b ∣ a)
    (localUnit : ∀ a : R, IsUnit (φ a) → IsUnit a)
    (y : R) (hy : (p : V)^n ∣ φ y) : (p : R)^n ∣ y := by
  rcases total ((p : R)^n) y with h | ⟨b,hb⟩
  · exact h
  obtain ⟨c,hc⟩ := hy
  have he : (p : V)^n = φ y * φ b := by
    simpa only [map_mul, map_pow, map_natCast] using congrArg φ hb
  have hu : c * φ b = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero n hp)
    rw [← mul_assoc, ← hc, ← he, mul_one]
  have unit : IsUnit b := localUnit b ⟨⟨φ b, c, (mul_comm (φ b) c).trans hu, hu⟩, rfl⟩
  obtain ⟨a,ha⟩ := unit.exists_right_inv
  exact ⟨a, by rw [hb, mul_assoc, ha, mul_one]⟩

theorem nearby_frame09 (φ : R →+* V) (hp : (p : V) ≠ 0)
    (total : ∀ a b : R, a ∣ b ∨ b ∣ a)
    (localUnit : ∀ a : R, IsUnit (φ a) → IsUnit a)
    (β : Module.Basis (Fin r) ℤ_[p] R)
    (w : Fin d → R) (i : Fin d) (hi : w i = 1)
    (N : AddSubgroup (Fin r → Fin d → ZMod (p^n)))
    (mem : ∀ y, y ∈ N ↔ ∃ a : R, (fun j k =>
      PadicInt.toZModPow (p := p) n (β.equivFun (a * w k) j)) = y)
    (π t : Module.End ℤ_[p] (Fin r × Fin d → ℤ_[p]))
    (ker : (LinearMap.ker (torsionReduction (p^n) π)).comap
      (multipleLattice ℤ_[p] (Fin r × Fin d → ℤ_[p]) (p^n)).mkQ = LinearMap.range t)
    (mark : ∀ z, z ∈ LinearMap.range t ↔
      (fun j k => PadicInt.toZModPow (p := p) n (z (j,k))) ∈ N) :
    (∀ z : Fin r → Fin d → ℤ_[p],
      along (φ.comp (algebraMap ℤ_[p] R)) (fun j => φ (β j)) ((p : V)^n)
        (fun k => φ (w k)) z ↔ ∃ y, π (nearbyUncurry p r d z) = (p : ℤ_[p])^n • y) ∧
    (∀ k, flat (φ.comp (algebraMap ℤ_[p] R)) (fun j => φ (β j))
      (fun j l => β.equivFun (w l) j) k = φ (w k)) := by
  refine nearby_betti_rank_inputs φ β w i (by rw [hi]; exact isUnit_one)
    (nearby_reflect_pow09 φ hp total localUnit) N ?_ π ?_
  · intro x
    rw [mem]
    apply exists_congr
    intro a
    exact nearby_quotient_eq_iff (n := n) (fun j k => β.equivFun (a * w k) j) x
  · intro z
    rw [← mark z, ← ker]
    rfl

#print axioms nearby_frame09
end Q473Plus.Lie.Nearby

