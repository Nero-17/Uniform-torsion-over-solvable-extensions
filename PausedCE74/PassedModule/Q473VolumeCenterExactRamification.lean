import Q473VolumeDiscRescaleCoordinates
import Q473VolumeCenterFixedParameter
namespace Q473Plus.Cad
open Fin.CommRing in
theorem volume_center_exact_ramification {S C : Type} [Fintype S] [Fintype C]
    (P : C → Type) [∀ c, Fintype (P c)] (e : C → ℕ) [∀ c, NeZero (e c)]
    (σ : Equiv.Perm S) (center : S → Σ c, P c)
    (chart : ∀ c (p : P c), Fin (e c) ≃ {s // center s = ⟨c,p⟩})
    (turn : ∀ c p j, σ (chart c p j).val = (chart c p (j+1)).val)
    (c : C) (p : P c) (j : Fin (e c))
    {K : Type*} [Field K] (ζ : Kˣ) (m : ℕ) (ord : orderOf ζ = m) (hm : 0 < m)
    (closed : (σ ^ m) (chart c p j).val = (chart c p j).val)
    : ∃ w x : volumeDiscRescaleFixed ζ (e c),
      (w : PowerSeries K) = PowerSeries.X ^ (m / e c) ∧
      (x : PowerSeries K) = PowerSeries.X ^ m ∧ x = w ^ e c ∧
      ∀ d : ℕ, (w ^ d ∣ x ∧ ¬ w ^ (d+1) ∣ x) ↔
        (∀ k : ℕ, (σ ^ k) (chart c p j).val = (chart c p j).val ↔ d ∣ k) := by
  have ret := volume_center_period P e σ center chart turn c p j
  obtain ⟨w,x,hw,hx,hxe,hdiv,_⟩ := volume_disc_rescale_exact_order ζ m (e c) ord hm
    ((ret m).mp closed) (Nat.pos_of_ne_zero (NeZero.ne _))
  refine ⟨w,x,hw,hx,hxe,?_⟩
  intro d
  rw [hdiv, hdiv]
  constructor
  · intro h
    have heq : d = e c := by omega
    rw [heq]
    exact ret
  · intro h
    have heq : d = e c := Nat.dvd_antisymm ((h _).mp ((ret _).mpr (dvd_refl _)))
      ((ret _).mp ((h _).mpr (dvd_refl _)))
    omega
end Q473Plus.Cad
