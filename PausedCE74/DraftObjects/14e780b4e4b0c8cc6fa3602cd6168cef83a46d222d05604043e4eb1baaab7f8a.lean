import Tate98L2
open CategoryTheory
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix
theorem kernel106P2 {g r s : ℕ} (analytic : GeometricUniformisation)
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (A : AbelianVariety K) {X Y : AbelianVariety L}
    (P : BinaryProduct X Y) (W : FinitePower P.variety 4)
    (i : W.variety.obj ≅ (Over.pullback (residueSpecMap K L)).obj A.obj)
    (law : ∀ T (x y : W.variety.sections T), fiberSections52A1 A W.variety i T (x + y) =
      fiberSections52A1 A W.variety i T x + fiberSections52A1 A W.variety i T y)
    (pair : ↥(division Y.Points 3) →+ (↥(division X.Points 3) →+
      Additive (rootsOfUnity 3 (AlgebraicClosure L))))
    (sep : Function.Injective pair)
    (eX : (Fin r → ZMod 3) ≃+ ↥(division X.Points 3))
    (eY : (Fin r → ZMod 3) ≃+ ↥(division Y.Points 3))
    (l : Additive (rootsOfUnity 3 (AlgebraicClosure L)) ≃+ ZMod 3)

    (e : (Fin s → ZMod 3) ≃+ ↥(division W.variety.Points 3))
    (w : geometricTate W.variety 3 ≃ₗ[ℤ_[3]] (FourPairs (Fin (2*g)) → ℤ_[3]))
    (σ : Gal L) :
    (∀ q, geo16Rep W.variety analytic σ q = geo16Rep W.variety analytic 1 q) ↔
      σ ∈ (geo7Rep W.variety e).ker := by
  let b : ↥(division X.Points 3) →+ ↥(division Y.Points 3) →+
      Additive (rootsOfUnity 3 (AlgebraicClosure L)) :=
    { toFun := fun a =>
        { toFun := fun d => pair d a
          map_zero' := by simp
          map_add' := by intro d t; simp }
      map_zero' := by
        apply AddMonoidHom.ext
        intro d
        exact map_zero (pair d)
      map_add' := by
        intro a z
        apply AddMonoidHom.ext
        intro d
        exact map_add (pair d) a z }
  have onto : Function.Surjective pair := by
    intro φ
    obtain ⟨d, hd⟩ := onto90H2 b eX eY l
      (fun d t h => sep (AddMonoidHom.ext fun a => h a)) φ
    exact ⟨d, AddMonoidHom.ext fun a => hd a⟩
  exact kernel98L2 analytic A P W i law (AddEquiv.ofBijective pair ⟨sep, onto⟩)
    eX eY l e w σ

end Q473Plus.Effect.RankTables
