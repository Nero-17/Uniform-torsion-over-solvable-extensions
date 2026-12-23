import s03_782_orbit

namespace Q473.CE74.TwoGeometry782
open Q473.Blocks782 (V)
open Q473.CE74.Move782 (B)

private theorem binary : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide

theorem common_one (u v : V (ZMod 2)) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ w, B u w = 1 ∧ B v w = 1 := by
  obtain ⟨x, _, hx⟩ := Move782.middle u hu
  obtain ⟨y, _, hy⟩ := Move782.middle v hv
  have ux := (binary (B u x)).resolve_left hx
  have vy := (binary (B v y)).resolve_left hy
  rcases binary (B v x) with vx | vx
  · rcases binary (B u y) with uy | uy
    · refine ⟨x + (1 : ZMod 2) • y, ?_, ?_⟩
      · rw [Move782.right_add, ux, uy, mul_zero, add_zero]
      · rw [Move782.right_add, vx, vy, one_mul, zero_add]
    · exact ⟨y, uy, vy⟩
  · exact ⟨x, ux, vx⟩

theorem common_perp (u v : V (ZMod 2)) :
    ∃ z, z ≠ 0 ∧ B u z = 0 ∧ B v z = 0 := by
  let f : V (ZMod 2) → ZMod 2 × ZMod 2 := fun x => (B u x, B v x)
  have hc : Fintype.card (ZMod 2 × ZMod 2) < Fintype.card (V (ZMod 2)) := by
    norm_num [V, Fintype.card_prod, ZMod.card]
  obtain ⟨x, y, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  have sub (a : V (ZMod 2)) : B a (x - y) = B a x - B a y := by
    simp [B] <;> ring
  have hu : B u x = B u y := congrArg Prod.fst he
  have hv : B v x = B v y := congrArg Prod.snd he
  exact ⟨x - y, sub_ne_zero.mpr hne, (sub u).trans (sub_eq_zero.mpr hu),
    (sub v).trans (sub_eq_zero.mpr hv)⟩

theorem perp_of_pairing_one (u v : V (ZMod 2)) (_h : B u v = 1) :
    ∃ z, z ≠ 0 ∧ B u z = 0 ∧ B v z = 0 :=
  common_perp u v

end Q473.CE74.TwoGeometry782

#print axioms Q473.CE74.TwoGeometry782.common_one
#print axioms Q473.CE74.TwoGeometry782.perp_of_pairing_one
