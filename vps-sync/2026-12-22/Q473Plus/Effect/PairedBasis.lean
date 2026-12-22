import Mathlib
namespace Q473Plus.Effect.Payload
theorem paired_basis {H : Type*} [AddCommGroup H] {N m : ℕ} (hN : 0 < N)
    (b : Fin m → H) (w : H →+ H →+ ZMod N) (tors : ∀ i, N • b i = 0)
    (dual : ∀ i, ∃ y, ∀ j, w (b j) y = if j = i then 1 else 0)
    (card : Nat.card {x : H // N • x = 0} = N ^ m) :
    Function.Injective (fun c : Fin m → ZMod N => ∑ i, (c i).val • b i) ∧
    ∀ x : H, N • x = 0 → ∃ c : Fin m → ZMod N, ∑ i, (c i).val • b i = x := by
  haveI : NeZero N := ⟨hN.ne'⟩
  have inj : Function.Injective (fun c : Fin m → ZMod N => ∑ i, (c i).val • b i) := by
    intro c d h
    funext i
    obtain ⟨y,hy⟩ := dual i
    let e : H →+ ZMod N := {
      toFun := fun x => w x y
      map_zero' := by simp
      map_add' := by intros; simp }
    have he (a : Fin m → ZMod N) : e (∑ j, (a j).val • b j) = a i := by
      rw [map_sum]
      simp only [map_nsmul, show ∀ j, e (b j) = if j = i then 1 else 0 from hy]
      simp [nsmul_eq_mul, mul_ite]
    exact (he c).symm.trans ((congrArg e h).trans (he d))
  refine ⟨inj, ?_⟩
  let f : (Fin m → ZMod N) → {x : H // N • x = 0} := fun c =>
    ⟨∑ i, (c i).val • b i, by
      rw [Finset.smul_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, tors i, smul_zero]⟩
  have hf : Function.Injective f := fun _ _ h => inj (congrArg Subtype.val h)
  have : Finite {x : H // N • x = 0} := Nat.finite_of_card_ne_zero (by rw [card]; positivity)
  letI := Fintype.ofFinite {x : H // N • x = 0}
  have bij : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨hf, ?_⟩
    rw [← Nat.card_eq_fintype_card (α := {x : H // N • x = 0}), card]
    simp [Fintype.card_fun, ZMod.card]
  intro x hx
  obtain ⟨c,hc⟩ := bij.2 ⟨x,hx⟩
  exact ⟨c,congrArg Subtype.val hc⟩
end Q473Plus.Effect.Payload
