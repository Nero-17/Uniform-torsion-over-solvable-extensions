import Mathlib

namespace Q473.CE74.Commutant2999

private theorem leftInverse {R : Type*} [Ring R] [IsSemisimpleRing R]
    (triv : ∀ e : R, e * e = e → e = 0 ∨ e = 1) (x : R) (hx : x ≠ 0) :
    ∃ y : R, y * x = 1 := by
  let I := Submodule.span R ({x} : Set R)
  obtain ⟨J, hJ⟩ := exists_isCompl I
  have hone : (1 : R) ∈ I ⊔ J := by rw [hJ.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hone
  obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp hu
  change y * x = u at hy
  have fix (a : R) (ha : a ∈ I) : a * u = a := by
    have eq : a * u + a * v = a := by rw [← mul_add, huv, mul_one]
    have hav : a * v ∈ I := by
      rw [show a * v = a - a * u from eq_sub_of_add_eq (by rw [add_comm]; exact eq)]
      exact I.sub_mem ha (I.smul_mem a hu)
    have hz := (Submodule.disjoint_def.mp hJ.disjoint) (a * v) hav (J.smul_mem a hv)
    simpa only [hz, add_zero] using eq
  rcases triv u (fix u hu) with h | h
  · have hh := fix x (Submodule.subset_span (Set.mem_singleton x))
    rw [h, mul_zero] at hh
    exact (hx hh.symm).elim
  · exact ⟨y, hy.trans h⟩

private theorem localOfLift {R : Type*} [Ring R] [Nontrivial R]
    (triv : ∀ e : R, e * e = e → e = 0 ∨ e = 1)
    (semi : IsSemisimpleRing (R ⧸ Ring.jacobson R))
    (lift : ∀ e : R ⧸ Ring.jacobson R, e * e = e →
      ∃ a : R, Ideal.Quotient.mk (Ring.jacobson R) a = e ∧ a * a = a) :
    IsLocalRing R := by
  let q := Ideal.Quotient.mk (Ring.jacobson R)
  have qt : ∀ e : R ⧸ Ring.jacobson R, e * e = e → e = 0 ∨ e = 1 := by
    intro e he
    obtain ⟨a, rfl, ha⟩ := lift e he
    rcases triv a ha with h | h
    · left; rw [h, map_zero]
    · right; rw [h, map_one]
  have unit (x : R) (y : R ⧸ Ring.jacobson R) (hy : y * q x = 1) : IsUnit x := by
    obtain ⟨z, hz⟩ := (show Function.Surjective q from Ideal.Quotient.mk_surjective) y
    have hm : z * x - 1 ∈ Ideal.jacobson (⊥ : Ideal R) := by
      rw [Ideal.jacobson_bot, ← Ideal.Quotient.eq_zero_iff_mem]
      change q (z * x - 1) = 0
      rw [map_sub, map_one, map_mul, hz, hy, sub_self]
    obtain ⟨s, hs⟩ := Ideal.exists_mul_sub_mem_of_sub_one_mem_jacobson (z * x) hm
    rw [Ideal.mem_bot, sub_eq_zero, ← mul_assoc] at hs
    let w := s * z
    have hw : w * x = 1 := hs
    have hi : x * w * (x * w) = x * w := by
      rw [← mul_assoc, mul_assoc x w x, hw, mul_one]
    rcases triv _ hi with h | h
    · have hx : x = 0 := by
        calc
          x = x * w * x := by rw [mul_assoc, hw, mul_one]
          _ = 0 := by rw [h, zero_mul]
      rw [hx, mul_zero] at hw
      exact (zero_ne_one hw).elim
    · exact isUnit_iff_exists.mpr ⟨w, h, hw⟩
  refine { isUnit_or_isUnit_of_add_one := ?_ }
  intro a b hab
  by_cases ha : q a = 0
  · right
    have he := congrArg q hab
    rw [map_add, ha, zero_add, map_one] at he
    exact unit b 1 (by rw [one_mul, he])
  · obtain ⟨y, hy⟩ := leftInverse qt (q a) ha
    exact Or.inl (unit a y hy)

theorem s11_b2999_2_local {p : ℕ} [Fact p.Prime]
    {G M : Type*} [Group G] [AddCommGroup M] [Module ℤ_[p] M]
    [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M] [Nontrivial M]
    (ρ : G →* Module.End ℤ_[p] M)
    (indecomp : ∀ U V : Submodule ℤ_[p] M, IsCompl U V →
      (∀ g : G, ∀ x ∈ U, ρ g x ∈ U) → (∀ g : G, ∀ x ∈ V, ρ g x ∈ V) →
      U = ⊥ ∨ V = ⊥) :
    let C := Subalgebra.centralizer ℤ_[p] (Set.range ρ)
    IsSemisimpleRing (C ⧸ Ring.jacobson C) →
    (∀ e : C ⧸ Ring.jacobson C, e * e = e →
      ∃ a : C, Ideal.Quotient.mk (Ring.jacobson C) a = e ∧ a * a = a) →
    IsLocalRing C := by
  intro C semi lift
  refine localOfLift ?_ semi lift
  intro e he
  let f : Module.End ℤ_[p] M := e.val
  have hf : IsIdempotentElem f := by
    have h := congrArg (fun a : C => a.val) he
    exact h
  have comm (g : G) (x : M) : ρ g (f x) = f (ρ g x) :=
    LinearMap.congr_fun ((Subalgebra.mem_centralizer_iff ℤ_[p]).mp e.property (ρ g)
      (Set.mem_range_self g)) x
  have hr : ∀ g : G, ∀ x ∈ LinearMap.range f, ρ g x ∈ LinearMap.range f := by
    rintro g _ ⟨x, rfl⟩
    exact ⟨ρ g x, (comm g x).symm⟩
  have hk : ∀ g : G, ∀ x ∈ LinearMap.ker f, ρ g x ∈ LinearMap.ker f := by
    intro g x hx
    change f x = 0 at hx
    change f (ρ g x) = 0
    rw [← comm, hx, map_zero]
  rcases indecomp _ _ (LinearMap.IsIdempotentElem.isCompl hf) hr hk with h | h
  · left
    apply Subtype.ext
    exact LinearMap.range_eq_bot.mp h
  · right
    apply Subtype.ext
    change f = 1
    apply LinearMap.ext
    intro x
    apply LinearMap.ker_eq_bot.mp h
    exact LinearMap.congr_fun (show f * f = f from hf) x

end Q473.CE74.Commutant2999
