import Q473.Limit.RankOne

namespace Q473.Limit.Line1923
open Module

variable {k L : Type} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]
    {r g : ℕ} (β : Basis (Fin r) k L)

theorem blocks_injective (g : ℕ) :
    Function.Injective (combineBlocks (N := Fin (2*g)) (k := k) β) := by
  have hd : finrank k (Fin r × Fin (2*g) → k) = finrank k (Fin (2*g) → L) := by
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp [Module.finrank_eq_card_basis β, Nat.mul_comm]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr
    (combineBlocks_surjective β)

theorem image_iff (w : Fin (2*g) → L) (U : Submodule k (Fin r × Fin (2*g) → k)) :
    combineBlocks β '' (U : Set (Fin r × Fin (2*g) → k)) =
      Set.range (fun c : L => c • w) ↔ U = restrictedLine β w := by
  have hi : combineBlocks β '' (restrictedLine β w : Set (Fin r × Fin (2*g) → k)) =
      Set.range (fun c : L => c • w) := image_restrictedLine β w
  rw [← hi]
  constructor
  · intro h
    exact SetLike.coe_injective ((blocks_injective β g).image_injective h)
  · rintro rfl
    rfl

theorem line_finrank (w : Fin (2*g) → L) (hw : w ≠ 0) :
    finrank k (restrictedLine β w) = r := by
  let e := LinearEquiv.ofBijective (combineBlocks (N := Fin (2*g)) (k := k) β)
    ⟨blocks_injective β g, combineBlocks_surjective β⟩
  let u := (LinearMap.toSpanSingleton L (Fin (2*g) → L) w).restrictScalars k
  have hu : Function.Injective u := smul_left_injective L hw
  have hm : (restrictedLine β w).map e.toLinearMap = LinearMap.range u := by
    apply SetLike.coe_injective
    exact (image_iff β w (restrictedLine β w)).mpr rfl
  rw [← e.finrank_map_eq (restrictedLine β w), hm, LinearMap.finrank_range_of_inj hu,
    Module.finrank_eq_card_basis β, Fintype.card_fin]

theorem line_ne_bot (w : Fin (2*g) → L) (hw : w ≠ 0) :
    restrictedLine β w ≠ ⊥ := by
  intro h
  have hd := line_finrank β w hw
  rw [h, finrank_bot] at hd
  have hp : 0 < finrank k L := Module.finrank_pos
  rw [Module.finrank_eq_card_basis β, Fintype.card_fin, ← hd] at hp
  exact (lt_irrefl 0) hp

end Q473.Limit.Line1923

