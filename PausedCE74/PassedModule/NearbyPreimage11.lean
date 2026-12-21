import NearbyFrame09
namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model Q473.Limit Q473.Rank
variable {p d r n : ℕ} [Fact p.Prime]
noncomputable def nearbyPreimage11 (N : AddSubgroup (Fin r → Fin d → ZMod (p^n))) :
    AddSubgroup (Fin r → Fin d → ℤ_[p]) :=
  N.comap (show (Fin r → Fin d → ℤ_[p]) →+ (Fin r → Fin d → ZMod (p^n)) from
    { toFun := fun z j k => PadicInt.toZModPow (p := p) n (z j k)
      map_zero' := by funext j k; simp
      map_add' := by intro x y; funext j k; simp })
theorem nearby_preimage_full_stable11 (N : AddSubgroup (Fin r → Fin d → ZMod (p^n)))
    (U : Subgroup (Mat d p)ˣ)
    (stable : ∀ u ∈ U, ∀ x ∈ N,
      (fun j => u.val.map (PadicInt.toZModPow (p := p) n) *ᵥ x j) ∈ N) :
    (∀ z : Fin r → Fin d → ℤ_[p], (p : ℤ_[p])^n • z ∈ nearbyPreimage11 N) ∧
    (∀ u ∈ U, ∀ z ∈ nearbyPreimage11 N, (fun j => u.val *ᵥ z j) ∈ nearbyPreimage11 N) := by
  let f := PadicInt.toZModPow (p := p) n
  constructor
  · intro z
    change (fun j k => PadicInt.toZModPow (p := p) n (((p : ℤ_[p])^n • z) j k)) ∈ N
    rw [(nearby_quotient_kernel (n := n) ((p : ℤ_[p])^n • z)).mpr
      (fun j k => ⟨z j k, rfl⟩)]
    exact N.zero_mem
  · intro u hu z hz
    change (fun j k => f ((u.val *ᵥ z j) k)) ∈ N
    have eq : (fun j k => f ((u.val *ᵥ z j) k)) =
        (fun j => u.val.map f *ᵥ (fun k => f (z j k))) := by
      funext j k
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]
    rw [eq]
    exact stable u hu _ hz
variable {R V : Type} [CommRing R] [Algebra ℤ_[p] R] [CommRing V] [IsDomain V]
theorem nearby_frame_preimage11 (φ : R →+* V) (hp : (p : V) ≠ 0)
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
      Function.curry z ∈ nearbyPreimage11 N) :
    (∀ z : Fin r → Fin d → ℤ_[p],
      along (φ.comp (algebraMap ℤ_[p] R)) (fun j => φ (β j)) ((p : V)^n)
        (fun k => φ (w k)) z ↔ ∃ y, π (nearbyUncurry p r d z) = (p : ℤ_[p])^n • y) ∧
    (∀ k, flat (φ.comp (algebraMap ℤ_[p] R)) (fun j => φ (β j))
      (fun j l => β.equivFun (w l) j) k = φ (w k)) :=
  nearby_frame09 φ hp total localUnit β w i hi N mem π t ker mark
#print axioms nearby_frame_preimage11
end Q473Plus.Lie.Nearby
