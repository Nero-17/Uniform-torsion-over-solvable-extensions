import Mathlib

namespace Q473.Fibre2751

variable {F G B A : Type*} [Group F] [Group G] [Group B] [Group A]

theorem conjugate_lift (i : F →* G) (p : G →* B) (ρ : G →* A)
    (hex : i.range = p.ker) (g : G) (x : F) :
    ∃ y : F, i y = g * i x * g⁻¹ ∧
      (ρ.comp i) y = ρ g * (ρ.comp i) x * (ρ g)⁻¹ := by
  have hx : i x ∈ p.ker := by
    rw [← hex]
    exact ⟨x, rfl⟩
  have hc : g * i x * g⁻¹ ∈ i.range := by
    rw [hex]
    change p (g * i x * g⁻¹) = 1
    change p (i x) = 1 at hx
    simp only [map_mul, map_inv, hx, mul_one, mul_inv_cancel]
  obtain ⟨y, hy⟩ := hc
  refine ⟨y, hy, ?_⟩
  simp only [MonoidHom.comp_apply, hy, map_mul, map_inv]

theorem fibre_normal (i : F →* G) (p : G →* B) (ρ : G →* A)
    (hex : i.range = p.ker) :
    (ρ.rangeRestrict.comp i).range.Normal ∧
    ((ρ.comp i).range.subgroupOf ρ.range).Normal := by
  have hn : (ρ.rangeRestrict.comp i).range.Normal := by
    constructor
    intro z hz a
    obtain ⟨x, rfl⟩ := hz
    obtain ⟨g, rfl⟩ := ρ.rangeRestrict_surjective a
    obtain ⟨y, _, hy⟩ := conjugate_lift i p ρ hex g x
    exact ⟨y, Subtype.ext hy⟩
  refine ⟨hn, ?_⟩
  have he : (ρ.comp i).range.subgroupOf ρ.range = (ρ.rangeRestrict.comp i).range := by
    ext z
    change (∃ x, (ρ.comp i) x = (z : A)) ↔ ∃ x, (ρ.rangeRestrict.comp i) x = z
    exact ⟨fun ⟨x, hx⟩ => ⟨x, Subtype.ext hx⟩,
      fun ⟨x, hx⟩ => ⟨x, congrArg Subtype.val hx⟩⟩
  rw [he]
  exact hn

end Q473.Fibre2751
