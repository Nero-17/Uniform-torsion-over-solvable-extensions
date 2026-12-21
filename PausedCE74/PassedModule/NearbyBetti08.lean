import NearbyRank06
import Q473.Limit.IsogenyInput

namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model Q473.Limit Q473.Rank
variable {p d r n : ℕ} [Fact p.Prime]
    {R V : Type} [CommRing R] [Algebra ℤ_[p] R] [CommRing V]

def nearbyUncurry (p r d : ℕ) [Fact p.Prime] :
    (Fin r → Fin d → ℤ_[p]) →ₗ[ℤ_[p]] (Fin r × Fin d → ℤ_[p]) where
  toFun z j := z j.1 j.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem nearby_betti_rank_inputs (φ : R →+* V) (β : Module.Basis (Fin r) ℤ_[p] R)
    (w : Fin d → R) (i : Fin d) (hi : IsUnit (w i))
    (reflect : ∀ y : R, (p : V)^n ∣ φ y → (p : R)^n ∣ y)
    (N : AddSubgroup (Fin r → Fin d → ZMod (p^n)))
    (mem : ∀ x : Fin r → Fin d → ℤ_[p],
        (fun j k => PadicInt.toZModPow (p := p) n (x j k)) ∈ N ↔
        ∃ a : R, ∀ j k, (p : ℤ_[p])^n ∣ β.equivFun (a * w k) j - x j k)
    (π : Module.End ℤ_[p] (Fin r × Fin d → ℤ_[p]))
    (mark : ∀ z : Fin r × Fin d → ℤ_[p],
      torsionReduction (p^n) π
        ((multipleLattice ℤ_[p] (Fin r × Fin d → ℤ_[p]) (p^n)).mkQ z) = 0 ↔
      (fun j k => PadicInt.toZModPow (p := p) n (z (j,k))) ∈ N) :
    (∀ z : Fin r → Fin d → ℤ_[p],
      along (φ.comp (algebraMap ℤ_[p] R)) (fun j => φ (β j)) ((p : V)^n)
        (fun k => φ (w k)) z ↔ ∃ y, π (nearbyUncurry p r d z) = (p : ℤ_[p])^n • y) ∧
    (∀ k, flat (φ.comp (algebraMap ℤ_[p] R)) (fun j => φ (β j))
      (fun j l => β.equivFun (w l) j) k = φ (w k)) := by
  refine nearby_rank_inputs φ β w i hi reflect N mem (π.comp (nearbyUncurry p r d)) ?_
  intro z
  have h := mark (nearbyUncurry p r d z)
  rw [torsionReduction_mk, ← LinearMap.mem_ker, Submodule.ker_mkQ,
    mem_multipleLattice_iff] at h
  have cast (y : Fin r × Fin d → ℤ_[p]) :
      (p : ℤ_[p])^n • y = (p^n : ℕ) • y := by
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  simp only [LinearMap.comp_apply, cast]
  refine h.symm.trans ?_
  apply exists_congr
  intro y
  first | exact Iff.rfl | exact eq_comm

#print axioms nearby_betti_rank_inputs
end Q473Plus.Lie.Nearby

