import Mathlib

namespace Q473.Division

variable (p n : ℕ) [Fact p.Prime]

/-- Reduction of units from level p^(n+1) to level p has kernel of order p^n. -/
theorem card_unitsReduction_ker :
    Nat.card (ZMod.unitsMap (dvd_pow_self p (Nat.succ_ne_zero n))).ker = p ^ n := by
  have hp : p.Prime := Fact.out
  have hsmall : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hlarge : Nat.card (ZMod (p ^ (n + 1)))ˣ = p ^ n * (p - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hp]
  have h := Subgroup.card_ker_mul_card_of_surjective
    (ZMod.unitsMap_surjective (dvd_pow_self p (Nat.succ_ne_zero n)))
  rw [hsmall, hlarge] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt) h

/-- All the higher cyclotomic layers over the first layer are p-groups. -/
theorem isPGroup_unitsReduction_ker :
    IsPGroup p (ZMod.unitsMap (dvd_pow_self p (Nat.succ_ne_zero n))).ker :=
  IsPGroup.of_card (card_unitsReduction_ker p n)

/-- For compatible characters, the higher character on the mod-p kernel has p-group image. -/
theorem isPGroup_cyclotomic_ker_map {G : Type*} [Group G]
    (χn : G →* (ZMod (p ^ (n + 1)))ˣ) (χ : G →* (ZMod p)ˣ)
    (hχ : (ZMod.unitsMap (dvd_pow_self p (Nat.succ_ne_zero n))).comp χn = χ) :
    IsPGroup p (χ.ker.map χn) := by
  apply (isPGroup_unitsReduction_ker p n).to_le
  rintro _ ⟨g, hg, rfl⟩
  exact (DFunLike.congr_fun hχ g).trans (MonoidHom.mem_ker.mp hg)

end Q473.Division
