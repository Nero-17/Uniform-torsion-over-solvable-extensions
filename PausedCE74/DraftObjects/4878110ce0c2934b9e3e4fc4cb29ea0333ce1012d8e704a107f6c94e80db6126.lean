import ProductSupport168
open AlgebraicGeometry CategoryTheory
namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem supportStalk168 {X : Scheme.{0}} (I : X.IdealSheafData)
    (x : X) (V : X.affineOpens) (hx : x ∈ V.1) :
    x ∈ I.support ↔ Ideal.map (X.presheaf.germ V.1 x hx).hom (I.ideal V) ≠ ⊤ := by
  let m := IsLocalRing.maximalIdeal (X.presheaf.stalk x)
  have eq : Ideal.map (X.presheaf.germ V.1 x hx).hom (I.ideal V) ≤ m ↔
      Ideal.map (X.presheaf.germ V.1 x hx).hom (I.ideal V) ≠ ⊤ := by
    constructor
    · intro h ht
      rw [ht] at h
      exact (show m.IsMaximal from inferInstance).ne_top (top_unique h)
    · intro h
      exact IsLocalRing.le_maximalIdeal h
  rw [← eq, Ideal.map_le_iff_le_comap,
    Scheme.IdealSheafData.mem_support_iff_of_mem (U := V) hx]
  simp only [Scheme.zeroLocus, Set.mem_iInter, Set.mem_compl_iff,
    Set.mem_setOf_eq, SetLike.mem_coe]
  change (∀ s ∈ I.ideal V, x ∉ X.basicOpen s) ↔ _
  constructor
  · intro h s hs
    exact (not_congr (X.mem_basicOpen s x hx)).mp (h s hs)
  · intro h s hs
    exact (not_congr (X.mem_basicOpen s x hx)).mpr (h hs)

theorem supportPower168 {X : Scheme.{0}} (I : X.IdealSheafData)
    (x : X) (V : X.affineOpens) (hx : x ∈ V.1) (n : ℕ) (hn : 0 < n) :
    x ∈ (I ^ n).support ↔ x ∈ I.support := by
  rw [supportStalk168 (I ^ n) x V hx, supportStalk168 I x V hx]
  change Ideal.map (X.presheaf.germ V.1 x hx).hom ((I.ideal V) ^ n) ≠ ⊤ ↔ _
  rw [Ideal.map_pow]
  apply not_congr
  constructor
  · intro h
    apply top_unique
    rw [← h]
    exact Ideal.pow_le_self hn.ne'
  · intro h
    rw [h]
    change (1 : Ideal (X.presheaf.stalk x)) ^ n = 1
    exact one_pow n
end Cartier473
