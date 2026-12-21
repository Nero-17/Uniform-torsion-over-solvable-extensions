import TateGeo136

namespace Q473Plus
open CategoryTheory Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables Matrix

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (A : AbelianVariety K) (W : AbelianVariety L)
    (i : W.obj ≅ (Over.pullback (residueSpecMap K L)).obj A.obj)

noncomputable def fiberSections52A1 (T) :
    W.sections T ≃ A.sections ((Over.map (residueSpecMap K L)).obj T) :=
  Equiv.trans
    (show W.sections T ≃ (T ⟶ (Over.pullback (residueSpecMap K L)).obj A.obj) from
      { toFun := fun x => (show T ⟶ W.obj from x) ≫ i.hom
        invFun := fun x => x ≫ i.inv
        left_inv := by
          intro x
          change ((show T ⟶ W.obj from x) ≫ i.hom) ≫ i.inv = _
          rw [Category.assoc, i.hom_inv_id, Category.comp_id]
        right_inv := by
          intro x
          change (x ≫ i.inv) ≫ i.hom = x
          rw [Category.assoc, i.inv_hom_id, Category.comp_id] })
    (overChange A (residueSpecMap K L) T)

variable (additive : ∀ T (x y : W.sections T),
    fiberSections52A1 A W i T (x + y) =
      fiberSections52A1 A W i T x + fiberSections52A1 A W i T y)

noncomputable def fiberModel52A1
    (law : ∀ T (x y : W.sections T), fiberSections52A1 A W i T (x + y) =
      fiberSections52A1 A W i T x + fiberSections52A1 A W i T y) :
    PullbackModel A (residueSpecMap K L) where
  variety := W
  eval T := { toEquiv := fiberSections52A1 A W i T, map_add' := law T }
  natural := by
    intro S T u x
    change overChange A (residueSpecMap K L) S
      ((u ≫ (show T ⟶ W.obj from x)) ≫ i.hom) = _
    rw [Category.assoc]
    exact overChange_natural A (residueSpecMap K L) u ((show T ⟶ W.obj from x) ≫ i.hom)

include i additive in
theorem fiberAction52A1 {g p : ℕ} [Fact p.Prime]
    (analytic : GeometricUniformisation) (dim : A.dim = 8*g) :
    ∃ b : geometricTate W p ≃ₗ[ℤ_[p]] (FourPairs (Fin (2*g)) → ℤ_[p]),
      ∀ s : Gal L, ∀ y, b (primaryGaloisRep W p s y) =
        (zarhinAction analytic p A dim (residueRestriction K L s)).val *ᵥ b y := by
  obtain ⟨D⟩ := exists_pullback_model A (residueSpecMap K L)
  exact compareModelAction136 D (fiberModel52A1 A W i additive) analytic dim

end Q473Plus
