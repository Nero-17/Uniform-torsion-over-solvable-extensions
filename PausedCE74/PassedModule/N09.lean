import M09

open Module
open scoped Classical
namespace Q473Plus.Cad

theorem branch_loop_fixed_iff {S : Type*} (loop : Equiv.Perm S)
    {e d : ℕ} [NeZero e] (chart : S ≃ Fin d × ZMod e)
    (step : ∀ x, chart (loop x) = ((chart x).1, (chart x).2 + 1))
    (x : S) (n : ℕ) : (loop ^ n) x = x ↔ e ∣ n := by
  have iterate (k : ℕ) :
      chart ((loop ^ k) x) = ((chart x).1, (chart x).2 + (k : ZMod e)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, step, ih]
      simp [add_assoc]
  rw [← chart.injective.eq_iff, iterate]
  change ((chart x).1, (chart x).2 + (n : ZMod e)) = chart x ↔ e ∣ n
  constructor
  · intro h
    have eq : (chart x).2 + (n : ZMod e) = (chart x).2 + 0 := by
      rw [add_zero]
      exact congrArg Prod.snd h
    exact (ZMod.natCast_eq_zero_iff n e).mp (add_left_cancel eq)
  · intro h
    rw [(ZMod.natCast_eq_zero_iff n e).mpr h, add_zero]

theorem marked_fibre_cycle_count {K B S C : Type*} [Field K] [CommRing B]
    [Algebra K B] [Fintype S] (branch : S → C) (marked : Finset C)
    (m : C → Ideal B) (e : C → ℕ) [∀ c, NeZero (e c)]
    (chart : ∀ c : ↥marked, {x // branch x = c.val} ≃
      Fin (finrank K (B ⧸ m c.val)) × ZMod (e c.val))
    (loop : Equiv.Perm S)
    (stay : ∀ x, branch (loop x) = branch x)
    (step : ∀ (c : ↥marked) (x : {x // branch x = c.val}),
      chart c ⟨loop x.val, (stay x.val).trans x.property⟩ =
        ((chart c x).1, (chart c x).2 + 1)) :
    (∑ c ∈ marked, e c * finrank K (B ⧸ m c)) =
        Fintype.card {x // branch x ∈ marked} ∧
    (∀ x, branch x ∈ marked → ∀ n : ℕ, (loop ^ n) x = x ↔ e (branch x) ∣ n) := by
  constructor
  · let partition : (Σ c : ↥marked, {x // branch x = c.val}) ≃
        {x // branch x ∈ marked} :=
      { toFun := fun a => ⟨a.2.val, a.2.property.symm ▸ a.1.property⟩
        invFun := fun x => ⟨⟨branch x.val, x.property⟩, ⟨x.val, rfl⟩⟩
        left_inv := by
          rintro ⟨⟨c, hc⟩, ⟨x, hx⟩⟩
          change branch x = c at hx
          subst c
          rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_congr partition, Fintype.card_sigma]
    refine (Finset.sum_attach marked (fun c => e c * finrank K (B ⧸ m c))).symm.trans ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.card_congr (chart c), Fintype.card_prod, Fintype.card_fin, ZMod.card, mul_comm]
  · intro x hx n
    let c : ↥marked := ⟨branch x, hx⟩
    let restricted : Equiv.Perm {y // branch y = c.val} :=
      { toFun := fun y => ⟨loop y.val, (stay y.val).trans y.property⟩
        invFun := fun y => ⟨loop.symm y.val, by
          rw [← stay (loop.symm y.val), loop.apply_symm_apply]
          exact y.property⟩
        left_inv := fun y => Subtype.ext (loop.symm_apply_apply y.val)
        right_inv := fun y => Subtype.ext (loop.apply_symm_apply y.val) }
    let point : {y // branch y = c.val} := ⟨x, rfl⟩
    have project (k : ℕ) : ((restricted ^ k) point).val = (loop ^ k) x := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        exact congrArg loop ih
    rw [← project n]
    have same : ((restricted ^ n) point).val = x ↔ (restricted ^ n) point = point :=
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    exact same.trans (branch_loop_fixed_iff restricted (chart c) (step c) point n)

end Q473Plus.Cad
