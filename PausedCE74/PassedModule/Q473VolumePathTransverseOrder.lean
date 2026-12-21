import Q473VolumeBranchTransverseOrder
namespace Q473Plus.Cad
open Fin.CommRing in
theorem volume_path_transverse_order {S T C : Type}
    (P : C → Type) (e : C → ℕ) [∀ c, NeZero (e c)]
    {K : Type*} [Field K] (G : Subgroup Kˣ) (ζ : G) (act : G →* Equiv.Perm S)
    (center : S → Σ c, P c)
    (chart : ∀ c (p : P c), Fin (e c) ≃ {s // center s = ⟨c,p⟩})
    (turn : ∀ c p j, act ζ (chart c p j).val = (chart c p (j+1)).val)
    (c : C) (p : P c) (m : ℕ) (ord : orderOf (ζ : Kˣ) = m) (hm : 0 < m)
    (L : S ≃ T) (τ : Equiv.Perm T) (path : ∀ s, τ (L s) = L (act ζ s)) :
    ∃ E : PowerSeries K ≃+* volumeDiscRescaleFixed (ζ : Kˣ) (e c),
      (E PowerSeries.X : PowerSeries K) = PowerSeries.X ^ (m / e c) ∧
      (E (PowerSeries.X ^ e c) : PowerSeries K) = PowerSeries.X ^ m ∧
      ∀ j : Fin (e c), ∀ b : ℕ,
      ((τ ^ b) (L (chart c p j).val) = L (chart c p j).val ↔ e c ∣ b) ∧
      ((τ ^ b) (L (chart c p j).val) = L (chart c p j).val → ∀ a : ℕ,
      (PowerSeries.X : PowerSeries K) ^ a ∣ (PowerSeries.X ^ e c) ^ (b / e c) ↔ a ≤ b) := by
  have hz : ζ ^ m = 1 := by
    apply Subtype.ext
    change (ζ : Kˣ) ^ m = 1
    rw [← ord, pow_orderOf_eq_one]
  have closed : (act ζ ^ m) (chart c p 0).val = (chart c p 0).val := by
    rw [← map_pow, hz, map_one]
    rfl
  obtain ⟨E,hX,hmX,hval⟩ := volume_branch_transverse_order P e (act ζ) center chart turn c p 0 (ζ : Kˣ) m ord hm closed
  refine ⟨E,hX,hmX,?_⟩
  intro j b
  have hiter (n : ℕ) (s : S) : (τ ^ n) (L s) = L ((act ζ ^ n) s) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ' τ, pow_succ' (act ζ), Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, path]
  have ret := volume_center_period P e (act ζ) center chart turn c p
  have iffret : (τ ^ b) (L (chart c p j).val) = L (chart c p j).val ↔ e c ∣ b := by
    rw [hiter, L.injective.eq_iff, ret j b]
  exact ⟨iffret, fun h => hval b ((ret 0 b).mpr (iffret.mp h))⟩
end Q473Plus.Cad
