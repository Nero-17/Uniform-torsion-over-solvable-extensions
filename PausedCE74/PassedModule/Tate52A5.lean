import TateGeo26
import TateGeo59

namespace Q473Plus.Cad.LevelThree
open TateFrame Q473.ITateProd Q473Plus.Cad.Fiber7
open Q473.Main Q473.Fields Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Effect.RankTables

variable {K : Type} [Field K] [NumberField K]
    (E : IntermediateField K (AlgebraicClosure K))
    (A : AbelianVariety K) (h : GeometricUniformisation)

noncomputable def restrictedFrame52A5 : Gal E →* Equiv.Perm (Standard A.dim) :=
  (geo7Rep A (geo12Frame A h)).comp (E.fixingSubgroup.subtype.comp (restriction26 E))

theorem restrictedFrame52A5_point (s : Gal E) (w : Standard A.dim) :
    (geo12Frame A h (restrictedFrame52A5 E A h s w)).val =
      (show Gal K from (restriction26 E s).val) • (geo12Frame A h w).val :=
  geo7_apply A (geo12Frame A h) (restriction26 E s).val w

theorem restrictedFrame52A5_tower (s : Gal E) (x : geometricTate A 3) :
    geo25Coordinates A h (primaryThreeIntRep A (restriction26 E s).val x) =
      restrictedFrame52A5 E A h s (geo25Coordinates A h x) :=
  geo59CoordinateAction A h (restriction26 E s).val x

theorem restrictedFrame52A5_fixed (w : Standard A.dim) :
    (∀ s : Gal E, restrictedFrame52A5 E A h s w = w) ↔
      ∀ t : E.fixingSubgroup, geo7Rep A (geo12Frame A h) t.val w = w := by
  constructor
  · intro hs t
    obtain ⟨s, rfl⟩ := restriction26_surj E t
    exact hs s
  · intro ht s
    exact ht (restriction26 E s)

end Q473Plus.Cad.LevelThree
