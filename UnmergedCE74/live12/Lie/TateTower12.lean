import TateZarhinFrame11

namespace Q473Plus.Lie.Grid.Model
open Matrix Q473Plus.Cad

variable {p g : ℕ} [Fact p.Prime] {V W Γ : Type*}
    [AddCommGroup V] [Module ℤ_[p] V] [AddCommGroup W] [Module ℤ_[p] W]
    [Group Γ] (ρ : Γ →* (V ≃ₗ[ℤ_[p]] V)) (σ : Γ →* (W ≃ₗ[ℤ_[p]] W))
    (B : Module.Basis (Fin (2*g)) ℤ_[p] (Fin 4 → V × W))

theorem zarhinTower12 [TopologicalSpace Γ] [∀ n : ℕ, TopologicalSpace (ZMod (p^n))]
    (H : Subgroup Γ) (x : Fin 4 → V × W)
    (hx : ∀ s ∈ H, ∀ j, ρ s (x j).1 = (x j).1)
    (hy : ∀ s ∈ H, ∀ j, σ s (x j).2 = (x j).2)
    (prim : ∃ i, ¬ (p : ℤ_[p]) ∣ B.repr x i) :
    let A := fun (n : ℕ) (s : H) =>
      (LinearMap.toMatrix B B (zarhinRep473 ρ σ s.val).toLinearMap).map (PadicInt.toZModPow n)
    let v := fun (n : ℕ) (j : Fin (2*g)) => PadicInt.toZModPow n (B.repr x j)
    ∃ i, (∀ n : ℕ, 0 < n → v n i ≠ 0) ∧
      (∀ n m : ℕ, n ≤ m → ∀ s t : H, ∀ j,
        (((A m s *ᵥ (A m t *ᵥ v m)) j).val : ZMod (p^n)) = v n j) ∧
      (∀ n, Continuous (fun u : H × H => A n (u.1 * u.2) *ᵥ v n)) ∧
      Continuous (fun u : H × H => fun n => A n u.1 *ᵥ (A n u.2 *ᵥ v n)) := by
  intro A v
  have fixed (n : ℕ) (s : H) : A n s *ᵥ v n = v n :=
    zarhinTateFixed06 ρ σ B H x hx hy s.val s.property n
  obtain ⟨i,hi⟩ := zarhinFixedPrimitive11 ρ σ B H x hx hy prim
  refine ⟨i, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [← fixed n 1]
    exact hi n hn 1
  · intro n m h s t j
    exact (tateFrameRestriction09 B (zarhinRep473 ρ σ) H s t x h j).trans
      (congrFun (fixed n (s*t)) j)
  · intro n
    have e : (fun u : H × H => A n (u.1 * u.2) *ᵥ v n) = fun _ => v n :=
      funext fun u => fixed n (u.1 * u.2)
    rw [e]
    exact continuous_const
  · have e : (fun u : H × H => fun n => A n u.1 *ᵥ (A n u.2 *ᵥ v n)) =
        fun _ => v := by
      funext u n
      rw [fixed, fixed]
    rw [e]
    exact continuous_const

end Q473Plus.Lie.Grid.Model
