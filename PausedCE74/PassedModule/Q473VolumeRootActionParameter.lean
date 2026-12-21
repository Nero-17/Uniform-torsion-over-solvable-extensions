import Q473VolumeCenterFixedParameter

namespace Q473Plus.Cad
open Fin.CommRing in
theorem volume_root_action_parameter {S C : Type} [Fintype S] [Fintype C]
    (P : C → Type) [∀ c, Fintype (P c)] (e : C → ℕ) [∀ c, NeZero (e c)]
    {K : Type*} [Field K] (G : Subgroup Kˣ) (ζ : G) (act : G →* Equiv.Perm S)
    (center : S → Σ c, P c)
    (chart : ∀ c (p : P c), Fin (e c) ≃ {s // center s = ⟨c,p⟩})
    (turn : ∀ c p j, act ζ (chart c p j).val = (chart c p (j+1)).val)
    (c : C) (p : P c) (m : ℕ) (ord : orderOf (ζ : Kˣ) = m) (hm : 0 < m)
    (A : Subring (PowerSeries K))
    (fixed : ∀ f : PowerSeries K, f ∈ A ↔ ∀ k : ℕ,
      act (ζ ^ k) (chart c p 0).val = (chart c p 0).val → ∀ n : ℕ,
      (((ζ : Kˣ) ^ k : Kˣ) : K) ^ n * PowerSeries.coeff n f = PowerSeries.coeff n f) :
    (∀ k : ℕ, ∀ j : Fin (e c),
      act (ζ ^ k) (chart c p j).val = (chart c p j).val ↔ e c ∣ k) ∧
    ∃ w : A, A.subtype w = (PowerSeries.X : PowerSeries K) ^ (m / e c) ∧
      A.subtype (w ^ e c) = (PowerSeries.X : PowerSeries K) ^ m ∧
      ∃! g : ℕ → K, rootDiscExpand (m / e c) g =
        fun n => PowerSeries.coeff n (A.subtype w) := by
  have ret (k : ℕ) (j : Fin (e c)) :
      act (ζ ^ k) (chart c p j).val = (chart c p j).val ↔ e c ∣ k := by
    rw [map_pow]
    exact volume_center_period P e (act ζ) center chart turn c p j k
  refine ⟨ret, ?_⟩
  have hζ : ζ ^ m = 1 := by
    apply Subtype.ext
    change (ζ : Kˣ) ^ m = 1
    rw [← ord, pow_orderOf_eq_one]
  have closed : (act ζ ^ m) (chart c p 0).val = (chart c p 0).val := by
    rw [← map_pow, hζ, map_one]
    rfl
  refine volume_center_fixed_parameter P e (act ζ) center chart turn c p 0
    (ζ : Kˣ) m ord hm closed A ?_
  intro f
  simp only [fixed f, map_pow]

end Q473Plus.Cad
