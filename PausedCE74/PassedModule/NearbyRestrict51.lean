import NearbyLinComb49
import NearbyMark12
namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model Q473.Limit Q473.Rank

theorem nearby_restrict_image51 {p d r n : ℕ} [Fact p.Prime]
    {σ : Type} [Fintype σ]
    (A : σ → Matrix (Fin d) (Fin d) ℤ)
    (c : Fin r → Fin r → σ → ℤ_[p])
    (N : AddSubgroup (Fin r → Fin d → ZMod (p^n)))
    (D : Subgroup (Mat d p)ˣ)
    (stable : ∀ u ∈ D, ∀ v ∈ nearbyPreimage11 N,
      (fun a => u.val *ᵥ v a) ∈ nearbyPreimage11 N)
    (t α : Module.End ℤ_[p] (Fin r × Fin d → ℤ_[p]))
    (mark : ∀ x, x ∈ LinearMap.range t ↔ Function.curry x ∈ nearbyPreimage11 N)
    (comp : ∀ x, integralBlockAction A (RingHom.id ℤ_[p]) c x = t (α x))
    (u : (Mat d p)ˣ) (hu : u ∈ D) (x : Fin r × Fin d → ℤ_[p]) :
    padicLatticeEquiv p (Fin r × Fin d)
      (Function.uncurry (fun a => u.val *ᵥ act (nearbyBlocks12 A c) (Function.curry x) a))
        ∈ curriedLattice p (nearbyPreimage11 N) := by
  have hx := (mark (integralBlockAction A (RingHom.id ℤ_[p]) c x)).mp
    ⟨α x, (comp x).symm⟩
  rw [nearby_integral_act12] at hx
  change Function.curry ((padicLatticeEquiv p (Fin r × Fin d)).symm
    (padicLatticeEquiv p (Fin r × Fin d) _)) ∈ nearbyPreimage11 N
  rw [Equiv.symm_apply_apply]
  exact stable u hu _ hx

#print axioms nearby_restrict_image51
end Q473Plus.Lie.Nearby
