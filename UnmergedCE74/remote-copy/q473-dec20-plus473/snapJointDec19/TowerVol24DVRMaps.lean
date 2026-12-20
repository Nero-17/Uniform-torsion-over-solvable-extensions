import TowerVol24Length
namespace Q473Plus.Cad

private theorem dvr_induce {K R X Y : Type} [Field K] [CommRing R]
    [CommRing X] [CommRing Y] [Module K X] [Module K Y]
    (q : R →+* X) (p : R →+* Y) (a : R)
    (sur : Function.Surjective q)
    (desc : ∀ x, q x = 0 → p (a * x) = 0)
    (scalars : ∀ t : K, ∃ b : R, (∀ x, q (b * x) = t • q x) ∧
      (∀ x, p (b * x) = t • p x)) :
    ∃ i : X →ₗ[K] Y, ∀ x, i (q x) = p (a * x) := by
  choose lift hl using sur
  let f : X → Y := fun x => p (a * lift x)
  have hf (x : R) : f (q x) = p (a * x) := by
    have h := desc (lift (q x) - x) (by rw [map_sub, hl, sub_self])
    rw [mul_sub, map_sub, sub_eq_zero] at h
    exact h
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ }, hf⟩
  · intro x y
    calc
      f (x + y) = f (q (lift x + lift y)) := by rw [map_add, hl, hl]
      _ = f x + f y := by rw [hf, mul_add, map_add]
  · intro t x
    obtain ⟨b, hb, hb'⟩ := scalars t
    change f (t • x) = t • f x
    calc
      f (t • x) = f (q (b * lift x)) := by rw [hb, hl]
      _ = t • f x := by rw [hf, mul_left_comm a b (lift x), hb']

theorem tower_dvr_principal_exact {K R : Type} [Field K] [CommRing R] [IsDomain R]
    (π : R) (hπ : π ≠ 0) (j : ℕ)
    {X Y Z : Type} [CommRing X] [CommRing Y] [CommRing Z]
    [Module K X] [Module K Y] [Module K Z]
    (q : R →+* X) (p : R →+* Y) (s : R →+* Z)
    (sq : Function.Surjective q) (sp : Function.Surjective p) (ss : Function.Surjective s)
    (kq : ∀ x, q x = 0 ↔ π ^ j ∣ x)
    (kp : ∀ x, p x = 0 ↔ π ^ (j+1) ∣ x)
    (ks : ∀ x, s x = 0 ↔ π ∣ x)
    (scalars : ∀ t : K, ∃ b : R, (∀ x, q (b * x) = t • q x) ∧
      (∀ x, p (b * x) = t • p x) ∧ (∀ x, s (b * x) = t • s x)) :
    ∃ i : X →ₗ[K] Y, ∃ r : Y →ₗ[K] Z,
      Function.Injective i ∧ Function.Surjective r ∧ LinearMap.range i = LinearMap.ker r := by
  have cancel (x : R) : p (π * x) = 0 ↔ q x = 0 := by
    rw [kp, kq, pow_succ', mul_dvd_mul_iff_left hπ]
  obtain ⟨i, hi⟩ := dvr_induce (K := K) q p π sq (fun x => (cancel x).2)
    (fun t => by
      obtain ⟨b, h, g, _⟩ := scalars t
      exact ⟨b, h, g⟩)
  have desc (x : R) (hx : p x = 0) : s (1 * x) = 0 := by
    rw [one_mul, ks]
    rw [kp, pow_succ'] at hx
    exact dvd_trans (dvd_mul_right π _) hx
  obtain ⟨r, hr⟩ := dvr_induce (K := K) p s 1 sp desc
    (fun t => by
      obtain ⟨b, _, g, h⟩ := scalars t
      exact ⟨b, g, h⟩)
  simp only [one_mul] at hr
  refine ⟨i, r, ?_, ?_, ?_⟩
  · intro u v huv
    obtain ⟨x, hx⟩ := sq (u - v)
    have h : p (π * x) = 0 := by rw [← hi, hx, map_sub, huv, sub_self]
    exact sub_eq_zero.mp (hx.symm.trans ((cancel x).1 h))
  · intro z
    obtain ⟨x, rfl⟩ := ss z
    exact ⟨p x, hr x⟩
  · ext y
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨x, rfl⟩ := sq u
      rw [hi, hr, ks]
      exact dvd_mul_right _ _
    · obtain ⟨x, rfl⟩ := sp y
      rw [hr, ks]
      rintro ⟨u, rfl⟩
      exact ⟨q u, hi u⟩

#print axioms tower_dvr_principal_exact
end Q473Plus.Cad
