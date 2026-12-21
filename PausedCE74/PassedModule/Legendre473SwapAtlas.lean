import Legendre473ProductFieldAtlas
import Legendre473MixedSwap

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem swapProductAtlas473 (b c : Bool)
    (h : addition_chart_value (productAtlasOpen473 (b,c))) :
    addition_chart_value (productAtlasOpen473 (c,b)) := by
  let U := productAtlasOpen473 (b,c)
  let V := productAtlasOpen473 (c,b)
  have hr : Set.range (V.ι ≫ pairFactorSwap.left) ⊆ Set.range U.ι := by
    rintro _ ⟨x,rfl⟩
    refine ⟨⟨_,?_⟩,rfl⟩
    have hx : x.val ∈ V := x.property
    constructor
    · change (pairFactorSwap ≫ prod.fst).left x.val ∈ (legendreIn b).opensRange
      rw [pairFactorSwap, prod.lift_fst]
      exact hx.2
    · change (pairFactorSwap ≫ prod.snd).left x.val ∈ (legendreIn c).opensRange
      rw [pairFactorSwap, prod.lift_snd]
      exact hx.1
  let k := IsOpenImmersion.lift U.ι (V.ι ≫ pairFactorSwap.left) hr
  have hk : k ≫ U.ι = V.ι ≫ pairFactorSwap.left := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨f,hf,ev⟩ := h
  change f ≫ fieldTarget.hom = U.ι ≫ pairOpenSource.hom at hf
  refine ⟨k ≫ f, ?_, ?_⟩
  · rw [Category.assoc, hf, ← Category.assoc, hk, Category.assoc, Over.w]
  · intro L _ _ _ p q a ha
    have he : (a ≫ k) ≫ U.ι = (prod.lift (fieldPoint q) (fieldPoint p)).left := by
      rw [Category.assoc, hk, ← Category.assoc]
      change a ≫ V.ι = _ at ha
      rw [ha]
      exact congrArg (fun t : fieldSource L ⟶ pairOpenSource => t.left)
        (pairFactorSwap_lift (fieldPoint p) (fieldPoint q))
    rw [← Category.assoc, add_comm]
    exact ev L q p (a ≫ k) he

end Q473.Legendre473
