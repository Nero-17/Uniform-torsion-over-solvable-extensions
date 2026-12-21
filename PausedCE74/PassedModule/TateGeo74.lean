import Q473Plus.Effect.WeilFamily

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety

theorem geo74Cyclic {W : Type} [AddCommGroup W] (card : Nat.card W = 3)
    (kill : ∀ x : W, (3 : ℕ) • x = 0) : Nonempty (W ≃+ ZMod 3) := by
  classical
  letI : Finite W := Nat.finite_of_card_ne_zero (by omega)
  letI : Nontrivial W := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, hx⟩ := exists_ne (0 : W)
  let f : ZMod 3 →+ W := {
    toFun := fun a => a.val • x
    map_zero' := by simp
    map_add' := by
      intro a b
      rw [ZMod.val_add, ← add_smul]
      generalize a.val + b.val = k
      calc
        _ = (k % 3 + 3 * (k / 3)) • x := by
          rw [add_smul, Nat.mul_comm 3, mul_smul, kill, smul_zero, add_zero]
        _ = k • x := by rw [Nat.mod_add_div] }
  have inj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr ?_
    intro a ha
    change a.val • x = 0 at ha
    have hlt := a.val_lt
    have hz : a.val = 0 := by
      by_contra hn
      rcases (show a.val = 1 ∨ a.val = 2 by omega) with h | h
      · rw [h, one_smul] at ha
        exact hx ha
      · rw [h] at ha
        have eq := kill x
        rw [show 3 = (2 : ℕ) + 1 by decide, add_smul, ha, zero_add, one_smul] at eq
        exact hx eq
    exact (ZMod.natCast_zmod_val a).symm.trans (by rw [hz, Nat.cast_zero])
  letI := Fintype.ofFinite W
  have bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card,
      Nat.card_eq_fintype_card, ZMod.card]⟩
  exact ⟨(AddEquiv.ofBijective f bij).symm⟩

theorem geo74Weil {K E : Type} [Field K] [Ring E] [StarRing E]
    {X : AbelianVariety K} {ident : E ≃+* ↥(geometricEndRing X)}
    (F : WeilFamily X ident) (card : Nat.card (F.W 1) = 3) :
    ∃ l : F.W 1 ≃+ ZMod 3, ∀ y z,
      (∀ x, l (F.pairing 1 x y) = l (F.pairing 1 x z)) → y = z := by
  obtain ⟨l⟩ := geo74Cyclic card (by simpa only [pow_one] using F.killed 1 (by decide))
  exact ⟨l, fun y z h => F.perfect 1 (by decide) y z (fun x => l.injective (h x))⟩

end Q473Plus.Effect.RankTables
