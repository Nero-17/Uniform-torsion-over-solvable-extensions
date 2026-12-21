import TateFrame09

namespace Q473Plus.Lie.Grid.Model
open Matrix Q473Plus.Cad

variable {p g : ℕ} [Fact p.Prime] {V W Γ : Type*}
    [AddCommGroup V] [Module ℤ_[p] V] [AddCommGroup W] [Module ℤ_[p] W]
    [Group Γ] (ρ : Γ →* (V ≃ₗ[ℤ_[p]] V)) (σ : Γ →* (W ≃ₗ[ℤ_[p]] W))
    (B : Module.Basis (Fin (2*g)) ℤ_[p] (Fin 4 → V × W))

theorem zarhinRestrictedTransition11 (H : Subgroup Γ) (s t : H)
    (x : Fin 4 → V × W) {n m : ℕ} (h : n ≤ m) (i : Fin (2*g)) :
    let A := fun u : Γ =>
      (LinearMap.toMatrix B B (zarhinRep473 ρ σ u).toLinearMap).map (PadicInt.toZModPow m)
    let v := fun j => PadicInt.toZModPow m (B.repr x j)
    (((A s.val *ᵥ (A t.val *ᵥ v)) i).val : ZMod (p^n)) =
      PadicInt.toZModPow n
        (B.repr (fun j => (ρ (s*t).val (x j).1, σ (s*t).val (x j).2)) i) := by
  intro A v
  exact (tateFrameRestriction09 B (zarhinRep473 ρ σ) H s t x h i).trans
    (congrFun (tateBasisReduction05 B (zarhinRep473 ρ σ) (s*t).val n x) i)

theorem zarhinFixedPrimitive11 (H : Subgroup Γ) (x : Fin 4 → V × W)
    (hx : ∀ s ∈ H, ∀ j, ρ s (x j).1 = (x j).1)
    (hy : ∀ s ∈ H, ∀ j, σ s (x j).2 = (x j).2)
    (prim : ∃ i, ¬ (p : ℤ_[p]) ∣ B.repr x i) :
    ∃ i, ∀ n : ℕ, 0 < n → ∀ s : H,
      ((LinearMap.toMatrix B B (zarhinRep473 ρ σ s.val).toLinearMap).map
        (PadicInt.toZModPow n) *ᵥ (fun j => PadicInt.toZModPow n (B.repr x j))) i ≠ 0 := by
  obtain ⟨i,hi⟩ := tateFramePrimitive09 B x prim
  refine ⟨i,?_⟩
  intro n hn s
  rw [zarhinTateFixed06 ρ σ B H x hx hy s.val s.property n]
  exact hi n hn

end Q473Plus.Lie.Grid.Model
