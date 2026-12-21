import Q473VolumeCenterPeriod
import Q473VolumeTransverseImage
import Q473VolumeTransverseTransport

namespace Q473Plus.Cad

open Fin.CommRing in
theorem volume_branch_transverse_order {S C : Type} (P : C → Type) (e : C → ℕ)
    [∀ c, NeZero (e c)] (σ : Equiv.Perm S) (center : S → Σ c, P c)
    (chart : ∀ c (p : P c), Fin (e c) ≃ {s // center s = ⟨c,p⟩})
    (turn : ∀ c p j, σ (chart c p j).val = (chart c p (j + 1)).val)
    (c : C) (p : P c) (j : Fin (e c))
    {K : Type*} [Field K] (ζ : Kˣ) (m : ℕ) (ord : orderOf ζ = m) (hm : 0 < m)
    (closed : (σ ^ m) (chart c p j).val = (chart c p j).val) :
    ∃ E : PowerSeries K ≃+* volumeDiscRescaleFixed ζ (e c),
      (E PowerSeries.X : PowerSeries K) = PowerSeries.X ^ (m / e c) ∧
      (E (PowerSeries.X ^ e c) : PowerSeries K) = PowerSeries.X ^ m ∧
      ∀ b : ℕ, (σ ^ b) (chart c p j).val = (chart c p j).val →
        ∀ a : ℕ, (PowerSeries.X : PowerSeries K) ^ a ∣
          (PowerSeries.X ^ e c) ^ (b / e c) ↔ a ≤ b := by
  have ret := volume_center_period P e σ center chart turn c p j
  have he := (ret m).mp closed
  have hp : 0 < e c := Nat.pos_of_ne_zero (NeZero.ne _)
  obtain ⟨E, _, hw, hx⟩ := volume_transverse_image ζ m (e c) ord hm he hp
    (Nat.div_pos (Nat.le_of_dvd hm he) hp)
  obtain ⟨w, hw', _, _, clear⟩ := volume_transverse_transport ζ m (e c) ord hm he hp
    E (PowerSeries.X ^ e c) hx
  have same : w = PowerSeries.X := E.injective (Subtype.ext (hw'.trans hw.symm))
  subst w
  exact ⟨E, hw, hx, fun b hb => clear b ((ret b).mp hb)⟩

#print axioms volume_branch_transverse_order
end Q473Plus.Cad
