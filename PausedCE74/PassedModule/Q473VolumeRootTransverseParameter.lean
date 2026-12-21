import Q473VolumeRootActionParameter
import Q473VolumeTransverseEquiv

namespace Q473Plus.Cad
open Fin.CommRing in
theorem volume_root_transverse_parameter {S C : Type} [Fintype S] [Fintype C]
    (P : C → Type) [∀ c, Fintype (P c)] (e : C → ℕ) [∀ c, NeZero (e c)]
    {K : Type*} [Field K] (G : Subgroup Kˣ) (ζ : G) (act : G →* Equiv.Perm S)
    (center : S → Σ c, P c)
    (chart : ∀ c (p : P c), Fin (e c) ≃ {s // center s = ⟨c,p⟩})
    (turn : ∀ c p j, act ζ (chart c p j).val = (chart c p (j+1)).val)
    (c : C) (p : P c) (m : ℕ) (ord : orderOf (ζ : Kˣ) = m) (hm : 0 < m)
    :
    (∀ k : ℕ, ∀ j : Fin (e c),
      act (ζ ^ k) (chart c p j).val = (chart c p j).val ↔ e c ∣ k) ∧
    Nonempty (PowerSeries K ≃+* volumeDiscRescaleFixed (ζ : Kˣ) (e c)) ∧
    ∃ w : volumeDiscRescaleFixed (ζ : Kˣ) (e c),
      (w : PowerSeries K) = PowerSeries.X ^ (m / e c) ∧
      (w : PowerSeries K) ^ e c = PowerSeries.X ^ m := by
  have ret (k : ℕ) :
      act (ζ ^ k) (chart c p 0).val = (chart c p 0).val ↔ e c ∣ k := by
    rw [map_pow]
    exact volume_center_period P e (act ζ) center chart turn c p 0 k
  have he : e c ∣ m := by
    apply (ret m).mp
    have hζ : ζ ^ m = 1 := by
      apply Subtype.ext
      change (ζ : Kˣ) ^ m = 1
      rw [← ord, pow_orderOf_eq_one]
    rw [hζ, map_one]
    rfl
  have hp : 0 < e c := Nat.pos_of_ne_zero (NeZero.ne _)
  have h := volume_root_action_parameter P e G ζ act center chart turn c p m ord hm
    (volumeDiscRescaleFixed (ζ : Kˣ) (e c)) (by
      intro f
      rw [volumeDiscRescaleFixed_iff]
      constructor
      · intro ha k hk n
        obtain ⟨a,rfl⟩ := (ret k).mp hk
        simpa only [pow_mul] using ha a n
      · intro hk a n
        simpa only [pow_mul] using hk (e c * a) ((ret _).mpr (dvd_mul_right _ _)) n)
  obtain ⟨w, hw, hpow, _⟩ := h.2
  rw [map_pow] at hpow
  exact ⟨h.1, ⟨volume_transverse_equiv (ζ : Kˣ) m (e c) ord hm he hp
    (Nat.div_pos (Nat.le_of_dvd hm he) hp)⟩, w, hw, hpow⟩
end Q473Plus.Cad
