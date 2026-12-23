import Mathlib

namespace Q473.S819

theorem coeff_units {R K : Type*} [CommRing R] [Field K]
    (red : R →+* K) (liftUnit : ∀ x, red x ≠ 0 → IsUnit x)
    (σ : K ≃+* K) (u t : K) (a b : R) (h : ℕ)
    (hu : u ≠ 0) (hd : 1 < orderOf u) (ho : Odd (orderOf u))
    (hs : σ u = u⁻¹) (ht : σ t = -t)
    (ha : σ (red a) = red a) (hb : σ (red b) = red b)
    (he : u ^ (2^h : ℕ) = red a + red b * t) :
    IsUnit a ∧ IsUnit b := by
  have descend (x : K) (hx : x ^ orderOf u = 1) (sq : x ^ 2 = 1) : x = 1 := by
    obtain ⟨k, hk⟩ := ho
    rw [hk, pow_add, pow_mul, sq, one_pow, one_mul, pow_one] at hx
    exact hx
  have nontriv (m : ℕ) : u ^ (2^m : ℕ) ≠ 1 := by
    induction m with
    | zero =>
      simp only [pow_zero, pow_one]
      intro e
      rw [e, orderOf_one] at hd
      exact (lt_irrefl _ hd)
    | succ m ih =>
      rw [pow_succ, pow_mul]
      intro e
      apply ih
      apply descend _ _ e
      rw [← pow_mul, Nat.mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  let x := u ^ (2^h : ℕ)
  have hx : x ≠ 0 := pow_ne_zero _ hu
  have conj : x⁻¹ = red a - red b * t := by
    have eq := congrArg σ he
    rw [map_pow, hs, inv_pow, map_add, map_mul, ha, hb, ht, mul_neg,
      ← sub_eq_add_neg] at eq
    exact eq
  have both : ¬ (red a = 0 ∨ red b = 0) := by
    intro bad
    have sq : (x⁻¹)^2 = x^2 := by
      rw [conj, show x = red a + red b * t from he]
      rcases bad with e | e <;> simp [e]
    have four : x^4 = 1 := by
      calc
        x^4 = (x⁻¹)^2 * x^2 := by rw [sq]; ring
        _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hx, one_pow]
    apply nontriv (h + 2)
    rw [pow_add, pow_mul]
    exact four
  exact ⟨liftUnit a (fun e => both (.inl e)), liftUnit b (fun e => both (.inr e))⟩

end Q473.S819

namespace Q473.Scalar828

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

def differences (P : Submodule R M) (G : Set (M → M)) : Submodule R M :=
  Submodule.span R {z | ∃ g ∈ G, ∃ x ∈ P, g x - x = z}

-- The exponential congruence is supplied at the chosen large radius.
theorem scalar_difference (P O F : Submodule R M) (p : R) (r m : ℕ)
    (hPO : P ≤ O) (hF : ∀ y ∈ O, p ^ m • y ∈ F)
    (a : R) (ha : ∃ b : R, a - 1 = p ^ (r + m) * b)
    (x : M) (hx : x ∈ P) :
    (∃ y ∈ P, a • x - x = p ^ (r + m) • y) ∧
    (∃ y ∈ F, a • x - x = p ^ r • y) := by
  obtain ⟨b, hb⟩ := ha
  have hy := P.smul_mem b hx
  have he : a • x - x = p ^ (r + m) • (b • x) := by
    rw [← mul_smul, ← hb, sub_smul, one_smul]
  refine ⟨⟨_, hy, he⟩, ⟨_, hF _ (hPO hy), ?_⟩⟩
  rw [he, pow_add, mul_smul]

theorem unchanged (P O F : Submodule R M) (p : R) (r m : ℕ)
    (hPO : P ≤ O) (hF : ∀ y ∈ O, p ^ m • y ∈ F)
    (G H : Set (M → M)) (hin : G ⊆ H)
    (stable : ∀ g ∈ G, ∀ x ∈ P, g x ∈ P)
    (old : ∀ y ∈ F, p ^ r • y ∈ differences P G)
    (factor : ∀ h ∈ H, ∃ g ∈ G, ∃ a : R,
      (∃ b : R, a - 1 = p ^ (r + m) * b) ∧ ∀ x ∈ P, h x = a • g x) :
    differences P H = differences P G := by
  unfold differences
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨h, hh, x, hx, rfl⟩
    obtain ⟨g, hg, a, ha, he⟩ := factor h hh
    obtain ⟨y, hy, eq⟩ :=
      (scalar_difference P O F p r m hPO hF a ha _ (stable g hg x hx)).2
    have hd : g x - x ∈ differences P G := by
      unfold differences
      exact Submodule.subset_span ⟨g, hg, x, hx, rfl⟩
    rw [he x hx, ← sub_add_sub_cancel (a • g x) (g x) x, eq]
    exact (differences P G).add_mem (old y hy) hd
  · apply Submodule.span_mono
    rintro _ ⟨g, hg, x, hx, rfl⟩
    exact ⟨g, hin hg, x, hx, rfl⟩

end Q473.Scalar828

namespace Q473.Local839

private theorem ordered {G : Type*} [Group G] (x : G) {a b : ℕ} (hab : a ≤ b) :
    x ^ a = x ^ b ↔ Nat.ModEq (orderOf x) a b := by
  rw [Nat.modEq_iff_dvd' hab, orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro e
    refine mul_left_cancel (show x ^ a * x ^ (b-a) = x ^ a * 1 from ?_)
    rw [← pow_add, Nat.add_sub_of_le hab, mul_one, e]
  · intro e
    calc
      x ^ a = x ^ a * x ^ (b-a) := by rw [e, mul_one]
      _ = x ^ b := by rw [← pow_add, Nat.add_sub_of_le hab]

private theorem periodic {G : Type*} [Group G] (x : G) (a b : ℕ) :
    x ^ a = x ^ b ↔ Nat.ModEq (orderOf x) a b := by
  rcases le_total a b with h | h
  · exact ordered x h
  · exact ⟨fun e => ((ordered x h).mp e.symm).symm,
      fun e => ((ordered x h).mpr e.symm).symm⟩

-- Division in the unit group also covers h > a.
theorem ratio {G : Type*} [Group G] (u : G) (d q a h : ℕ)
    (hu : orderOf u = d) (two : (ZMod d)ˣ)
    (ht : (two : ZMod d) = 2) (hq : orderOf two = q) :
    u ^ (2^a : ℕ) / u ^ (2^h : ℕ) = 1 ↔ Nat.ModEq q h a := by
  rw [div_eq_one, periodic, hu, ← ZMod.natCast_eq_natCast_iff]
  simp only [Nat.cast_pow, Nat.cast_ofNat, ← ht]
  have he : (↑two : ZMod d) ^ a = (↑two : ZMod d) ^ h ↔ two ^ h = two ^ a := by
    constructor
    · intro e
      apply Units.ext
      simpa using e.symm
    · intro e
      simpa using congrArg (fun x : (ZMod d)ˣ => (x : ZMod d)) e.symm
  rw [he, periodic, hq]

variable {R O : Type*} [CommRing R] [CommRing O] [Algebra R O]

-- Project along the generator 1 onto the omega coefficient.
theorem first (im : O →ₗ[R] R) (w : O) (hw : im w = 1)
    (basis : ∀ z : O, ∃ a b : R, z = algebraMap R O a + b • w)
    (v : Oˣ) (t y : R) :
    (∃ a b c : R, y = t * (a * im (v : O) + b * im (w * (v : O))) + t^2 * c)
      ↔ t ∣ y := by
  constructor
  · rintro ⟨a,b,c,rfl⟩
    exact ⟨a * im (v : O) + b * im (w * (v : O)) + t*c, by ring⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨a,b,e⟩ := basis ((z • w) * (↑v⁻¹ : O))
    have f := congrArg (fun x : O => im (x * (v : O))) e
    change im ((z • w) * (↑v⁻¹ : O) * (v : O)) =
      im ((algebraMap R O a + b • w) * (v : O)) at f
    rw [mul_assoc, Units.inv_mul, mul_one, add_mul, ← Algebra.smul_def,
      smul_mul_assoc, map_add, map_smul, map_smul, map_smul, hw] at f
    simp only [smul_eq_mul, mul_one] at f
    exact ⟨a,b,0, by rw [mul_zero, add_zero, ← f]⟩

def second (t x y : R) : Prop := ∃ a b : R, y = t * x * a + t^2 * b

open scoped Classical
theorem second_range (im : O →ₗ[R] R) (h1 : im 1 = 0)
    (v : Oˣ) (hn : v ≠ 1 → IsUnit (im (v : O))) (t y : R) :
    second t (im (v : O)) y ↔ (if v = 1 then t^2 else t) ∣ y := by
  classical
  by_cases e : v = 1
  · subst v
    simp [second, h1, dvd_def]
  rw [if_neg e]
  constructor
  · rintro ⟨a,b,rfl⟩
    exact ⟨im (v : O) * a + t*b, by ring⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨k,hk⟩ := hn e
    refine ⟨(↑k⁻¹ : R) * a, 0, ?_⟩
    rw [← hk, mul_zero, add_zero, mul_assoc, ← mul_assoc (k : R), Units.mul_inv, one_mul]

theorem inverse_range (t x y : R) : second t (-x) y ↔ second t x y := by
  constructor <;> rintro ⟨a,b,rfl⟩ <;> exact ⟨-a,b,by ring⟩

theorem colength (r L : ℤ) (h a q : ℕ) :
    4*r*2^h + L + (if Nat.ModEq q h a then 2*L else L) - 4*(2*L) =
      4*r*2^h - 6*L + (if Nat.ModEq q h a then L else 0) := by
  split <;> ring

end Q473.Local839

namespace Q473.ProductD3
open Scalar828 Local839
open scoped Classical

variable {R K M : Type*} [CommRing R] [Field K] [AddCommGroup M] [Module R M]

theorem scale_pair (a b : R) (ha : IsUnit a) (hb : IsUnit b)
    (x y : M) :
    Submodule.span R ({a • x, b • y} : Set M) = Submodule.span R ({x,y} : Set M) := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with e | e
    · rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · intro z hz
    rcases Set.mem_insert_iff.mp hz with e | e
    · rw [e]
      have h := (Submodule.span R ({(u : R) • x, (v : R) • y} : Set M)).smul_mem
        (↑u⁻¹ : R) (Submodule.subset_span (show (u : R) • x ∈ ({(u : R) • x, (v : R) • y} : Set M) by simp))
      rwa [← mul_smul, Units.inv_mul, one_smul] at h
    · change z = y at e
      rw [e]
      have h := (Submodule.span R ({(u : R) • x, (v : R) • y} : Set M)).smul_mem
        (↑v⁻¹ : R) (Submodule.subset_span (show (v : R) • y ∈ ({(u : R) • x, (v : R) • y} : Set M) by simp))
      rwa [← mul_smul, Units.inv_mul, one_smul] at h

theorem compose_d3_product
    (red : R →+* K) (liftUnit : ∀ x, red x ≠ 0 → IsUnit x)
    (σ : K ≃+* K) (u t : K) (a b : R) (h : ℕ)
    (hu : u ≠ 0) (hd : 1 < orderOf u) (ho : Odd (orderOf u))
    (hs : σ u = u⁻¹) (ht : σ t = -t)
    (ha : σ (red a) = red a) (hb : σ (red b) = red b)
    (he : u ^ (2^h : ℕ) = red a + red b * t)
    (P O F : Submodule R M) (p : R) (r L : ℕ) (x y : M)
    (hPO : P ≤ O) (hF : ∀ z ∈ O, p ^ (2*L) • z ∈ F)
    (G H : Set (M → M)) (hin : G ⊆ H)
    (stable : ∀ g ∈ G, ∀ z ∈ P, g z ∈ P)
    (old : ∀ z ∈ F, p ^ r • z ∈ differences P G)
    (factor : ∀ f ∈ H, ∃ g ∈ G, ∃ c : R,
      (∃ k : R, c - 1 = p ^ (r + 2*L) * k) ∧ ∀ z ∈ P, f z = c • g z)
    (v : Kˣ) (hv : (v : K) = u) (d q i : ℕ)
    (hvd : orderOf v = d) (two : (ZMod d)ˣ)
    (htwo : (two : ZMod d) = 2) (hq : orderOf two = q) :
    (IsUnit a ∧ IsUnit b) ∧
    (Submodule.span R ({a • x, b • (p^L • y)} : Set M) =
      Submodule.span R ({x, p^L • y} : Set M)) ∧
    differences P H = differences P G ∧
    (v ^ (2^i : ℕ) / v ^ (2^h : ℕ) = 1 ↔ Nat.ModEq q h i) ∧
    (4*(r : ℤ)*2^h + L +
      (if v ^ (2^i : ℕ) / v ^ (2^h : ℕ) = 1 then 2*(L : ℤ) else (L : ℤ)) - 4*(2*(L : ℤ)) =
      4*(r : ℤ)*2^h - 6*(L : ℤ) + (if Nat.ModEq q h i then (L : ℤ) else 0)) := by
  subst u
  have units := S819.coeff_units red liftUnit σ (v : K) t a b h hu hd ho hs ht ha hb he
  have period := Local839.ratio v d q i h hvd two htwo hq
  refine ⟨units, scale_pair a b units.1 units.2 x (p^L • y),
    unchanged P O F p r (2*L) hPO hF G H hin stable old factor, period, ?_⟩
  simp only [period]
  exact Local839.colength r L h i q

end Q473.ProductD3
