import CharFree12
namespace Q473Plus.Lie.Nearby
variable {p r d n : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Algebra ℤ_[p] O]

theorem basis_dvd_of_all_coordinates13 (β : Module.Basis (Fin r) ℤ_[p] O)
    (a : O) (h : ∀ j, (p : ℤ_[p])^n ∣ β.equivFun a j) :
    (p : O)^n ∣ a := by
  choose c hc using h
  have eq : a = (p : ℤ_[p])^n • β.equivFun.symm c := by
    apply β.equivFun.injective
    rw [map_smul, LinearEquiv.apply_symm_apply]
    funext j
    exact hc j
  exact ⟨β.equivFun.symm c, by simpa only [Algebra.smul_def, map_pow, map_natCast] using eq⟩

theorem marked_projection_injective13 (β : Module.Basis (Fin r) ℤ_[p] O)
    (u : Fin d → O) (i : Fin d) (hi : u i = 1)
    (N : AddSubgroup (Fin r → Fin d → ZMod (p^n)))
    (mem : ∀ y, y ∈ N ↔ ∃ a : O, (fun j k =>
      PadicInt.toZModPow (p := p) n (β.equivFun (a * u k) j)) = y) :
    Function.Injective (fun y : N => fun j => y.val j i) := by
  have ker (y : Fin r → Fin d → ZMod (p^n)) (hy : y ∈ N)
      (h : ∀ j, y j i = 0) : y = 0 := by
    obtain ⟨a,rfl⟩ := (mem y).mp hy
    have zero (z : ℤ_[p]) : PadicInt.toZModPow (p := p) n z = 0 ↔ (p : ℤ_[p])^n ∣ z := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    have ha : ∀ j, (p : ℤ_[p])^n ∣ β.equivFun a j := by
      intro j
      apply (zero _).mp
      simpa only [hi, mul_one] using h j
    obtain ⟨b,hb⟩ := basis_dvd_of_all_coordinates13 β a ha
    funext j k
    apply (zero _).mpr
    have eq : a * u k = (p : ℤ_[p])^n • (b * u k) := by
      rw [hb, mul_assoc, Algebra.smul_def, map_pow, map_natCast]
    rw [eq, map_smul, Pi.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  intro y z h
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply ker _ (N.sub_mem y.property z.property)
  intro j
  exact sub_eq_zero.mpr (congrFun h j)

end Q473Plus.Lie.Nearby
