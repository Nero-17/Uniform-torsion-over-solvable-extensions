import TateLimit08
namespace Q473Plus.Lie.Grid.Model
open Matrix
variable {p g : ℕ} [Fact p.Prime] {T Γ : Type*}
    [AddCommGroup T] [Module ℤ_[p] T] [Group Γ]
    (B : Module.Basis (Fin (2*g)) ℤ_[p] T) (ρ : Γ →* (T ≃ₗ[ℤ_[p]] T))

theorem tateFrameCompatible09 (x : T) :
    ∃ v : ∀ n : ℕ, Fin (2*g) → ZMod (p^n),
      (∀ n i, v n i = PadicInt.toZModPow n (B.repr x i)) ∧
      ∀ n m : ℕ, n ≤ m → ∀ i, ((v m i).val : ZMod (p^n)) = v n i := by
  refine ⟨fun n i => PadicInt.toZModPow n (B.repr x i), fun _ _ => rfl, ?_⟩
  intro n m h i
  exact Q473.ITateProd.reduce_val h (B.repr x i)

theorem tateFrameRestriction09 (H : Subgroup Γ) (s t : H) (x : T)
    {n m : ℕ} (h : n ≤ m) (i : Fin (2*g)) :
    let A := fun (k : ℕ) (u : Γ) =>
      (LinearMap.toMatrix B B (ρ u).toLinearMap).map (PadicInt.toZModPow k)
    let v := fun (k : ℕ) => fun j => PadicInt.toZModPow k (B.repr x j)
    (((A m s.val *ᵥ (A m t.val *ᵥ v m)) i).val : ZMod (p^n)) =
      (A n (s*t).val *ᵥ v n) i :=
  tateLimitAction08 B (ρ.comp H.subtype) s t x h i

theorem tateFramePrimitive09 (x : T)
    (prim : ∃ i, ¬ (p : ℤ_[p]) ∣ B.repr x i) :
    ∃ i, ∀ n : ℕ, 0 < n → PadicInt.toZModPow n (B.repr x i) ≠ 0 := by
  obtain ⟨i,hi⟩ := prim
  refine ⟨i,?_⟩
  intro n hn hz
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hz
  apply hi
  exact dvd_trans (by simpa using pow_dvd_pow (p : ℤ_[p]) (show 1 ≤ n from hn)) hz

end Q473Plus.Lie.Grid.Model
