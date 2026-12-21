import Q473VolumeCenterPeriod
import Q473VolumeDiscFixedParameter
namespace Q473Plus.Cad
open Fin.CommRing in
theorem volume_center_fixed_parameter {S C : Type} [Fintype S] [Fintype C]
    (P : C → Type) [∀ c, Fintype (P c)] (e : C → ℕ) [∀ c, NeZero (e c)]
    (σ : Equiv.Perm S) (center : S → Σ c, P c)
    (chart : ∀ c (p : P c), Fin (e c) ≃ {s // center s = ⟨c,p⟩})
    (turn : ∀ c p j, σ (chart c p j).val = (chart c p (j+1)).val)
    (c : C) (p : P c) (j : Fin (e c))
    {K : Type*} [Field K] (ζ : Kˣ) (m : ℕ) (ord : orderOf ζ = m) (hm : 0 < m)
    (closed : (σ ^ m) (chart c p j).val = (chart c p j).val)
    (A : Subring (PowerSeries K))
    (fixed : ∀ f : PowerSeries K, f ∈ A ↔ ∀ k : ℕ,
      (σ ^ k) (chart c p j).val = (chart c p j).val → ∀ n : ℕ,
      ((ζ ^ k : Kˣ) : K) ^ n * PowerSeries.coeff n f = PowerSeries.coeff n f) :
    ∃ w : A, A.subtype w = (PowerSeries.X : PowerSeries K) ^ (m / e c) ∧
      A.subtype (w ^ e c) = (PowerSeries.X : PowerSeries K) ^ m ∧
      ∃! g : ℕ → K, rootDiscExpand (m / e c) g =
        fun n => PowerSeries.coeff n (A.subtype w) := by
  have ret := volume_center_period P e σ center chart turn c p j
  apply volume_disc_fixed_parameter ζ m (e c) ord hm ((ret m).mp closed)
    (Nat.pos_of_ne_zero (NeZero.ne _)) A
  intro f
  rw [fixed f]
  constructor
  · intro h a n
    simpa only [pow_mul] using h (e c * a) ((ret _).mpr (dvd_mul_right _ _)) n
  · intro h k hk n
    obtain ⟨a,rfl⟩ := (ret k).mp hk
    simpa only [pow_mul] using h a n

theorem volume_center_action_closed {S : Type} {G : Type*} [Group G]
    (act : G →* Equiv.Perm S) (ζ : G) (m : ℕ) (ord : orderOf ζ = m)
    (s : S) : (act ζ ^ m) s = s := by
  rw [← map_pow, ← ord, pow_orderOf_eq_one, map_one]
  rfl

end Q473Plus.Cad
