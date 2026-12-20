import Mathlib

namespace Q473Plus.Effect.Payload.HilbertGroup

theorem cartier_of_power_local {R : Type*} [CommRing R] [IsLocalRing R]
    (I : Ideal R) (n : ℕ) (hn : 0 < n) (h : R)
    (reg : Function.Injective (fun t : R => h * t))
    (eq : I ^ n = Ideal.span {h}) :
    ∃ x : R, I = Ideal.span {x} ∧ Function.Injective (fun t : R => x * t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ'] at eq
  have factor : ∀ x ∈ I, ∀ y ∈ I ^ k, ∃ t : R, x * y = h * t := by
    intro x hx y hy
    exact Ideal.mem_span_singleton.mp (eq ▸ Ideal.mul_mem_mul hx hy :
      x * y ∈ Ideal.span {h})
  have good : ∃ x ∈ I, ∃ y ∈ I ^ k, ∃ u : R, x * y = h * u ∧ IsUnit u := by
    by_contra bad
    let J : Ideal R := {
      carrier := {z | ∃ t ∈ IsLocalRing.maximalIdeal R, z = h * t}
      zero_mem' := ⟨0, (IsLocalRing.maximalIdeal R).zero_mem, (mul_zero h).symm⟩
      add_mem' := by
        rintro a b ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
        exact ⟨s+t, (IsLocalRing.maximalIdeal R).add_mem hs ht, (mul_add h s t).symm⟩
      smul_mem' := by
        rintro a b ⟨t, ht, rfl⟩
        exact ⟨a*t, (IsLocalRing.maximalIdeal R).mul_mem_left a ht, mul_left_comm a h t⟩ }
    have inside : I * I ^ k ≤ J := by
      apply Ideal.mul_le.mpr
      intro x hx y hy
      obtain ⟨t, ht⟩ := factor x hx y hy
      exact ⟨t, show ¬ IsUnit t from fun hu => bad ⟨x,hx,y,hy,t,ht,hu⟩, ht⟩
    have hh : h ∈ J := inside (by rw [eq]; exact Ideal.subset_span (Set.mem_singleton h))
    change ∃ t ∈ IsLocalRing.maximalIdeal R, h = h * t at hh
    obtain ⟨t, ht, e⟩ := hh
    have et : t = 1 := reg (e.symm.trans (mul_one h).symm)
    exact (show ¬ IsUnit t from ht) (et.symm ▸ isUnit_one)
  obtain ⟨x, hx, y, hy, u, e, hu⟩ := good
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have d : x * (y * v) = h := by rw [← mul_assoc, e, mul_assoc, hv, mul_one]
  refine ⟨x, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)), ?_⟩
  · intro z hz
    obtain ⟨t, ht⟩ := factor z hz y hy
    apply Ideal.mem_span_singleton.mpr
    refine ⟨t * v, reg ?_⟩
    change h * z = h * (x * (t * v))
    calc
      h * z = x * ((z * y) * v) := by rw [← d]; ring
      _ = h * (x * (t * v)) := by rw [ht]; ring
  · intro a b hab
    change x * a = x * b at hab
    apply reg
    change h * a = h * b
    rw [← d, mul_comm x, mul_assoc (y * v) x a, mul_assoc (y * v) x b, hab]

theorem cartier_stalks_of_hyperplane (X : AlgebraicGeometry.Scheme)
    (I : ∀ p : X, Ideal (X.presheaf.stalk p)) (N : ℕ) (hN : 0 < N)
    (sectionEq : ∀ p : X, ∃ h : X.presheaf.stalk p,
      Function.Injective (fun t => h * t) ∧ I p ^ (2*N) = Ideal.span {h}) :
    ∀ p : X, ∃ x : X.presheaf.stalk p, I p = Ideal.span {x} ∧
      Function.Injective (fun t => x * t) := by
  intro p
  obtain ⟨h, reg, eq⟩ := sectionEq p
  exact cartier_of_power_local (I p) (2*N) (by omega) h reg eq

end Q473Plus.Effect.Payload.HilbertGroup
