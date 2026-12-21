import Q473VolumeFixedDiscLayers

namespace Q473Plus.Cad

theorem volume_inertia_coe_pow {K : Type*} [Field K] (u : Kˣ) (n : ℕ) :
    (↑(u ^ n) : K) = (u : K) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    change (↑(u ^ n) : K) * (u : K) = _
    rw [ih]

theorem volume_disc_inertia_fixed {K : Type*} [Field K]
    (ζ : Kˣ) (m e : ℕ) (ord : orderOf ζ = m) (hm : 0 < m)
    (he : e ∣ m) (hp : 0 < e) (f : PowerSeries K) :
    (∀ a n : ℕ, (((ζ ^ e) ^ a : Kˣ) : K) ^ n * PowerSeries.coeff n f =
      PowerSeries.coeff n f) ↔
      ∃! g : ℕ → K, rootDiscExpand (m / e) g = fun n => PowerSeries.coeff n f := by
  have hd : 0 < m / e := Nat.div_pos (Nat.le_of_dvd hm he) hp
  have charEq (n : ℕ) : ((ζ ^ e : Kˣ) : K) ^ n = 1 ↔ m / e ∣ n := by
    have h : ((ζ ^ e : Kˣ) : K) ^ n = 1 ↔ (ζ ^ e) ^ n = 1 := by
      rw [← volume_inertia_coe_pow]
      exact ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩
    rw [h, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, ord]
    calc
      m ∣ e * n ↔ e * (m / e) ∣ e * n := by
        rw [Nat.mul_comm e (m / e), Nat.div_mul_cancel he]
      _ ↔ m / e ∣ n := Nat.mul_dvd_mul_iff_left hp
  rw [← rootDiscFixed (m / e) hd (fun n => ((ζ ^ e : Kˣ) : K) ^ n) charEq]
  constructor
  · intro h n
    simpa using h 1 n
  · intro h a n
    rw [volume_inertia_coe_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ, mul_assoc, h n]
      exact ih

end Q473Plus.Cad
