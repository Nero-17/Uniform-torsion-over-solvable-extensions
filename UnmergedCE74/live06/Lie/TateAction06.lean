import TateBasis05
import ITateAction
import ITateResidue

namespace Q473Plus.Lie.Grid.Model
open Matrix Q473Plus.Cad

variable {p g : ℕ} [Fact p.Prime] {V W Γ : Type*}
    [AddCommGroup V] [Module ℤ_[p] V] [AddCommGroup W] [Module ℤ_[p] W]
    [Group Γ] (ρ : Γ →* (V ≃ₗ[ℤ_[p]] V)) (σ : Γ →* (W ≃ₗ[ℤ_[p]] W))
    (B : Module.Basis (Fin (2*g)) ℤ_[p] (Fin 4 → V × W))

theorem zarhinTateTransition06 (s : Γ) (x : Fin 4 → V × W)
    {n m : ℕ} (h : n ≤ m) (i : Fin (2*g)) :
    (((((LinearMap.toMatrix B B (zarhinRep473 ρ σ s).toLinearMap).map
      (PadicInt.toZModPow m) *ᵥ (fun j => PadicInt.toZModPow m (B.repr x j))) i).val) :
        ZMod (p^n)) =
      PadicInt.toZModPow n (B.repr (fun j => (ρ s (x j).1, σ s (x j).2)) i) := by
  rw [tateBasisReduction05 B (zarhinRep473 ρ σ) s m x]
  exact Q473.ITateProd.reduce_val h (B.repr (zarhinRep473 ρ σ s x) i)

theorem zarhinTateFixed06 (H : Subgroup Γ) (x : Fin 4 → V × W)
    (hx : ∀ s ∈ H, ∀ j, ρ s (x j).1 = (x j).1)
    (hy : ∀ s ∈ H, ∀ j, σ s (x j).2 = (x j).2)
    (s : Γ) (hs : s ∈ H) (n : ℕ) :
    (LinearMap.toMatrix B B (zarhinRep473 ρ σ s).toLinearMap).map
      (PadicInt.toZModPow n) *ᵥ (fun j => PadicInt.toZModPow n (B.repr x j)) =
        (fun j => PadicInt.toZModPow n (B.repr x j)) := by
  have e : zarhinRep473 ρ σ s x = x := by
    funext j
    rw [zarhinRep473_apply_coord, hx s hs j, hy s hs j]
  rw [tateBasisReduction05 B (zarhinRep473 ρ σ) s n x, e]

end Q473Plus.Lie.Grid.Model
