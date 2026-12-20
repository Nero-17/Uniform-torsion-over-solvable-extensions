import IImageGalois
import IRigidGeometricQuot
import ImageLevel473

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
  (analytic : GeometricUniformisation) (p : ℕ) [Fact p.Prime] (n : ℕ)

theorem geometricTowerFixed473 (H : Subgroup (Field.absoluteGaloisGroup K))
    (k : ℕ) (x : geometricTate A p) :
    (x.val n).val ∈ fixed53 (D H k) ↔
      ∀ g ∈ (D H k).map (primaryGaloisRep A p),
        ∃ y : geometricTate A p, (p ^ n : ℕ) • y = g x - x := by
  constructor
  · rintro hx _ ⟨g,hg,rfl⟩
    apply (level_kernel _ n).mp
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    exact Subtype.ext (Subtype.ext (hx g hg))
  · intro hx g hg
    have h := (level_kernel _ n).mpr (hx _ ⟨g,hg,rfl⟩)
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at h
    exact congrArg (fun z => z.val.val) h

include analytic in
theorem geometricTowerLift473 (z : division A.Points (p ^ n)) :
    ∃ x : geometricTate A p, (x.val n).val = z.val := by
  obtain ⟨q,hq⟩ := (geometricQuot473 A p n analytic).surjective z
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective q
  exact ⟨x,congrArg Subtype.val hq⟩

end Q473Plus.Effect.RankTables
