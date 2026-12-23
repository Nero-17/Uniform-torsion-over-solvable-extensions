import Mathlib

open scoped Pointwise

namespace Q473.Scaling839

variable {p : ℕ} [Fact p.Prime]

private theorem scaling {V : Type} [AddCommGroup V] [Module ℤ_[p] V]
    (e : V ≃ₗ[ℤ_[p]] (Fin 4 → ℤ_[p])) (n : ℕ) (M : Submodule ℤ_[p] V) :
    Nat.card (V ⧸ ((p : ℤ_[p]) ^ n • M)) = p ^ (4*n) * Nat.card (V ⧸ M) := by
  let a := (p : ℤ_[p]) ^ n
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have ha : a ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp)
  let f : V →+ V := {
    toFun := fun x => a • x
    map_zero' := smul_zero a
    map_add' := fun x y => smul_add a x y }
  have hf : Function.Injective f := by
    intro x y h
    change a • x = a • y at h
    apply e.injective
    apply_fun e at h
    rw [map_smul, map_smul] at h
    funext i
    exact mul_left_cancel₀ ha (congrFun h i)
  let r : ℤ_[p] →+* ZMod (p ^ n) := PadicInt.toZModPow n
  let g : V →+ (Fin 4 → ZMod (p ^ n)) := {
    toFun := fun x i => r (e x i)
    map_zero' := by funext i; simp
    map_add' := by intro x y; funext i; simp }
  have hg : Function.Surjective g := by
    intro y
    choose z hz using fun i => ZMod.ringHom_surjective r (y i)
    refine ⟨e.symm z, ?_⟩
    funext i
    change r (e (e.symm z) i) = y i
    rw [e.apply_symm_apply, hz]
  have hr (x : ℤ_[p]) : r x = 0 ↔ a ∣ x := by
    change x ∈ RingHom.ker (PadicInt.toZModPow n : ℤ_[p] →+* ZMod (p ^ n)) ↔ _
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  have heq : f.range = g.ker := by
    ext x
    change (∃ y, a • y = x) ↔ g x = 0
    constructor
    · rintro ⟨y, rfl⟩
      funext i
      change r (e (a • y) i) = 0
      rw [hr, map_smul, Pi.smul_apply, smul_eq_mul]
      exact dvd_mul_right _ _
    · intro hx
      have hd (i : Fin 4) : a ∣ e x i := (hr _).mp (congrFun hx i)
      choose z hz using hd
      refine ⟨e.symm z, e.injective ?_⟩
      rw [map_smul, e.apply_symm_apply]
      exact funext fun i => (hz i).symm
  have hi : f.range.index = p ^ (4*n) := by
    rw [heq, AddSubgroup.index_ker, g.range_eq_top_of_surjective hg,
      AddSubgroup.card_top, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul, Nat.mul_comm n]
  have hm : (a • M).toAddSubgroup = M.toAddSubgroup.map f := by
    ext x
    exact Submodule.mem_smul_pointwise_iff_exists x a M
  change (a • M).toAddSubgroup.index = p ^ (4*n) * M.toAddSubgroup.index
  rw [hm, AddSubgroup.index_map, f.ker_eq_bot hf, sup_bot_eq, hi, Nat.mul_comm]

theorem quadratic_scaling (D : ℤ_[p]) (n : ℕ)
    (M : Submodule ℤ_[p] (QuadraticAlgebra ℤ_[p] D 0 × QuadraticAlgebra ℤ_[p] D 0)) :
    Nat.card ((QuadraticAlgebra ℤ_[p] D 0 × QuadraticAlgebra ℤ_[p] D 0) ⧸
      ((p : ℤ_[p]) ^ n • M)) =
    p ^ (4*n) * Nat.card ((QuadraticAlgebra ℤ_[p] D 0 × QuadraticAlgebra ℤ_[p] D 0) ⧸ M) := by
  let O := QuadraticAlgebra ℤ_[p] D 0
  have h : Module.finrank ℤ_[p] (O × O) = 4 := by
    dsimp [O]
    norm_num [Module.finrank_prod, QuadraticAlgebra.finrank_eq_two]
  exact scaling (Module.finBasisOfFinrankEq ℤ_[p] (O × O) h).equivFun n M

end Q473.Scaling839
