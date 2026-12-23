import Mathlib
namespace Q473Plus.Volume.KernelCover2464
variable {G H : Type*} [Group G] [Group H] [Finite H] (ρ : G →* H)

def sheetAction : MulAction G ρ.range where
  smul g x := ρ.rangeRestrict g * x
  one_smul x := by change ρ.rangeRestrict 1 * x = x; rw [map_one, one_mul]
  mul_smul g h x := by change ρ.rangeRestrict (g * h) * x = ρ.rangeRestrict g * (ρ.rangeRestrict h * x); rw [map_mul, mul_assoc]

theorem transitive (x y : ρ.range) :
    ∃ g : G, (sheetAction ρ).smul g x = y := by
  obtain ⟨g, hg⟩ := (y * x⁻¹ : ρ.range).property
  have eq : ρ.rangeRestrict g = y * x⁻¹ := Subtype.ext hg
  refine ⟨g, ?_⟩
  change ρ.rangeRestrict g * x = y
  rw [eq, inv_mul_cancel_right]

theorem stabilizer (x : ρ.range) (g : G) :
    (sheetAction ρ).smul g x = x ↔ g ∈ ρ.ker := by
  change ρ.rangeRestrict g * x = x ↔ ρ g = 1
  constructor
  · intro he
    have eq : ρ.rangeRestrict g = 1 := mul_right_cancel (he.trans (one_mul x).symm)
    exact congrArg Subtype.val eq
  · intro he
    have eq : ρ.rangeRestrict g = 1 := Subtype.ext he
    rw [eq, one_mul]

theorem regular_deck (x y : ρ.range) :
    ∃ e : Equiv.Perm ρ.range, e x = y ∧
      ∀ g : G, ∀ z : ρ.range, e ((sheetAction ρ).smul g z) =
        (sheetAction ρ).smul g (e z) := by
  refine ⟨Equiv.mulRight (x⁻¹ * y), ?_, ?_⟩
  · change x * (x⁻¹ * y) = y
    exact mul_inv_cancel_left x y
  · intro g z
    exact mul_assoc (ρ.rangeRestrict g) z (x⁻¹ * y)

theorem normal_degree :
    ρ.ker.Normal ∧ Finite (G ⧸ ρ.ker) ∧ Nat.card (G ⧸ ρ.ker) = Nat.card ρ.range := by
  let e := QuotientGroup.quotientKerEquivRange ρ
  exact ⟨inferInstance, Finite.of_injective e e.injective, Nat.card_congr e.toEquiv⟩

end Q473Plus.Volume.KernelCover2464
