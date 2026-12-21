import TateGeo12

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Cad.LevelThree Q473Plus.Cad.Fiber7
variable {K : Type} [Field K] [NumberField K] (A B : AbelianVariety K)
  (h : GeometricUniformisation)
  (pair : ↥(division A.Points 3) →+ ↥(division B.Points 3) →+ ZMod 3)

noncomputable def geo63Pair : Standard A.dim →+ Standard B.dim →+ ZMod 3 where
  toFun x := (pair (geo12Frame A h x)).comp (geo12Frame B h).toAddMonoidHom
  map_zero' := by ext y; simp
  map_add' x z := by ext y; simp

theorem geo63Perfect
    (left : ∀ x x', (∀ y, pair x y = pair x' y) → x = x')
    (right : ∀ y y', (∀ x, pair x y = pair x y') → y = y')
    (χ : Field.absoluteGaloisGroup K → ZMod 3)
    (gal : ∀ s x y, pair (geo7Point A s x) (geo7Point B s y) = χ s * pair x y) :
    (∀ x x', (∀ y, geo63Pair A B h pair x y = geo63Pair A B h pair x' y) → x = x') ∧
    (∀ y y', (∀ x, geo63Pair A B h pair x y = geo63Pair A B h pair x y') → y = y') ∧
    ∀ s x y, geo63Pair A B h pair (geo7Perm A (geo12Frame A h) s x)
      (geo7Perm B (geo12Frame B h) s y) = χ s * geo63Pair A B h pair x y := by
  refine ⟨?_, ?_, ?_⟩
  · intro x x' he
    apply (geo12Frame A h).injective
    apply left
    intro y
    obtain ⟨z, rfl⟩ := (geo12Frame B h).surjective y
    exact he z
  · intro y y' he
    apply (geo12Frame B h).injective
    apply right
    intro x
    obtain ⟨z, rfl⟩ := (geo12Frame A h).surjective x
    exact he z
  · intro s x y
    change pair (geo12Frame A h ((geo12Frame A h).symm (geo7Point A s (geo12Frame A h x))))
      (geo12Frame B h ((geo12Frame B h).symm (geo7Point B s (geo12Frame B h y)))) =
        χ s * pair (geo12Frame A h x) (geo12Frame B h y)
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, gal]

end Q473Plus.Effect.RankTables
