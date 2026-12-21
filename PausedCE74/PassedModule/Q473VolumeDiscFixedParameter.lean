import Q473VolumeDiscInertia

namespace Q473Plus.Cad

theorem volume_disc_fixed_parameter {K : Type*} [Field K]
    (ζ : Kˣ) (m e : ℕ) (ord : orderOf ζ = m) (hm : 0 < m)
    (he : e ∣ m) (hp : 0 < e) (A : Subring (PowerSeries K))
    (fixed : ∀ f : PowerSeries K, f ∈ A ↔
      ∀ a n : ℕ, (((ζ ^ e) ^ a : Kˣ) : K) ^ n * PowerSeries.coeff n f =
        PowerSeries.coeff n f) :
    ∃ w : A, A.subtype w = (PowerSeries.X : PowerSeries K) ^ (m / e) ∧
      A.subtype (w ^ e) = (PowerSeries.X : PowerSeries K) ^ m ∧
      ∃! g : ℕ → K, rootDiscExpand (m / e) g =
        fun n => PowerSeries.coeff n (A.subtype w) := by
  have hζ : (ζ ^ e) ^ (m / e) = 1 := by
    rw [← pow_mul, Nat.mul_comm, Nat.div_mul_cancel he, ← ord]
    exact pow_orderOf_eq_one ζ
  have hmem : (PowerSeries.X : PowerSeries K) ^ (m / e) ∈ A := by
    apply (fixed _).mpr
    intro a n
    by_cases hn : n = m / e
    · subst n
      have hu : ((ζ ^ e) ^ a) ^ (m / e) = 1 := by
        rw [← pow_mul, Nat.mul_comm a, pow_mul, hζ, one_pow]
      rw [← volume_inertia_coe_pow, hu, Units.val_one, one_mul]
    · simp [PowerSeries.coeff_X_pow, hn, Ne.symm hn]
  refine ⟨⟨_, hmem⟩, rfl, ?_, ?_⟩
  · change ((PowerSeries.X : PowerSeries K) ^ (m / e)) ^ e = _
    rw [← pow_mul, Nat.div_mul_cancel he]
  · exact (volume_disc_inertia_fixed ζ m e ord hm he hp _).mp ((fixed _).mp hmem)

end Q473Plus.Cad