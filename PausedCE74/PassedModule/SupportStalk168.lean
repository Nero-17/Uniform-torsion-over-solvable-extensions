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
  have hz (S : Set Γ(X,V.1)) : x ∈ X.zeroLocus S ↔ ∀ s ∈ S, x ∉ X.basicOpen s := by
    simp [Scheme.zeroLocus, RingedSpace.zeroLocus, Scheme.basicOpen,
      Set.mem_iUnion, Set.mem_iInter, Set.mem_compl_iff]
  rw [hz]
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
    apply top_unique
    intro y _
    have hm : (1 : X.presheaf.stalk x) ∈ (⊤ : Ideal (X.presheaf.stalk x)) := Submodule.mem_top
    have hpow := Ideal.pow_mem_pow hm n
    rw [one_pow] at hpow
    simpa only [mul_one] using ((⊤ : Ideal (X.presheaf.stalk x)) ^ n).mul_mem_left y hpow
end Cartier473
