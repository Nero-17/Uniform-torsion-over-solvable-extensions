import Mathlib

namespace Q473.LocalPairA

variable {ι : Type} [Fintype ι] (L : AddSubgroup (ι → ℤ)) [L.FiniteIndex]

/-- The degree of the winding quotient clears every winding vector. -/
theorem clear_winding (x : ι → ℤ) : L.index • x ∈ L := by
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change (QuotientAddGroup.mk' L) (L.index • x) = 0
  rw [map_nsmul, AddSubgroup.index_eq_card]
  exact card_nsmul_eq_zero'

/-- Deck labels on a punctured root fibre, after choosing a lift of its basepoint. -/
noncomputable def rootLattice : AddSubgroup (ι → ℤ) := (nsmulAddMonoidHom (α := ι → ℤ) L.index).range

theorem root_le : rootLattice L ≤ L := by
  rintro _ ⟨x, rfl⟩
  exact clear_winding L x

/-- The intermediate diagonal subgroup consists of winding labels from L. -/
noncomputable def diagonal : AddSubgroup ((ι → ℤ) ⧸ rootLattice L) :=
  L.map (QuotientAddGroup.mk' (rootLattice L))

theorem same_orbit (x y : ι → ℤ) :
    (∃ d : diagonal L, d.val + QuotientAddGroup.mk' (rootLattice L) x =
      QuotientAddGroup.mk' (rootLattice L) y) ↔
    QuotientAddGroup.mk' L x = QuotientAddGroup.mk' L y := by
  constructor
  · rintro ⟨⟨_, z, hz, rfl⟩, h⟩
    change QuotientAddGroup.mk' (rootLattice L) z + _ = _ at h
    rw [← map_add] at h
    have hm : z + x - y ∈ rootLattice L := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change QuotientAddGroup.mk' (rootLattice L) (z + x - y) = 0
      rw [map_sub, h, sub_self]
    have he : QuotientAddGroup.mk' L (z + x - y) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (root_le L hm)
    have hz0 : QuotientAddGroup.mk' L z = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hz
    rw [map_sub, map_add, hz0, zero_add] at he
    exact sub_eq_zero.mp he
  · intro h
    have hm : y - x ∈ L := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change QuotientAddGroup.mk' L (y - x) = 0
      rw [map_sub, h, sub_self]
    refine ⟨⟨QuotientAddGroup.mk' (rootLattice L) (y - x), y - x, hm, rfl⟩, ?_⟩
    change QuotientAddGroup.mk' (rootLattice L) (y - x) + _ = _
    rw [← map_add, sub_add_cancel]

end Q473.LocalPairA
