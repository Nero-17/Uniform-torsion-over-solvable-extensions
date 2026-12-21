import TateNative6Matrix
import TateGeo143
import TateGeo7
import TateGeo46
import IRigidGeometricQuot
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix Q473Plus.Cad.Fiber7

theorem matrixLevelsNative9 {g : ℕ} (analytic : GeometricUniformisation)
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (A : AbelianVariety K) (dim : A.dim = 8*g)
    {X Y : AbelianVariety L} (P : BinaryProduct X Y) (W : FinitePower P.variety 4)
    (D : PullbackModel A (residueSpecMap K L))
    (cover : Over (Spec (.of L)) ⥤ Over (Spec (.of L)))
    (π : cover ⟶ 𝟭 _)
    (localMap : ∀ T, W.variety.sections (cover.obj T) ≃+ D.variety.sections (cover.obj T))
    (nat : ∀ {S T} (u : S ⟶ T) (x : W.variety.sections (cover.obj T)),
      localMap S (W.variety.restrict (cover.map u) x) = D.variety.restrict (cover.map u) (localMap T x))
    (eff : ∀ T, EffectiveEpi (π.app T))
    (cmp : ∀ T, W.variety.sections (pullback (π.app T) (π.app T)) ≃+
      D.variety.sections (pullback (π.app T) (π.app T)))
    (ua : ∀ T x, D.variety.restrict (pullback.fst (π.app T) (π.app T)) (localMap T x) =
      cmp T (W.variety.restrict (pullback.fst (π.app T) (π.app T)) x))
    (ub : ∀ T x, D.variety.restrict (pullback.snd (π.app T) (π.app T)) (localMap T x) =
      cmp T (W.variety.restrict (pullback.snd (π.app T) (π.app T)) x))
    (b : ↥(division X.Points 3) →+ ↥(division Y.Points 3) →+
      Additive (rootsOfUnity 3 (AlgebraicClosure L)))
    (left : ∀ a, (∀ d, b a d = 0) → a = 0)
    (right : ∀ d, (∀ a, b a d = 0) → d = 0)
    {r : ℕ} (e : (Fin r → ZMod 3) ≃+ ↥(division W.variety.Points 3))
    :
    ∃ w : geometricTate W.variety 3 ≃ₗ[ℤ_[3]] (FourPairs (Fin (2*g)) → ℤ_[3]),
      (∀ s : Gal L, ∀ y, w (primaryGaloisRep W.variety 3 s y) =
        (zarhinAction analytic 3 A dim (residueRestriction K L s)).val *ᵥ w y) ∧
      ∀ H : Subgroup (Gal L),
        ((∀ s ∈ H, (zarhinAction analytic 3 A dim (residueRestriction K L s)).val = 1) ↔
          ∀ s ∈ H, ∀ n : ℕ, ∀ x : ↥(division W.variety.Points (3^n)), s • x.val = x.val) ∧
        ((∀ s ∈ H, (zarhinAction analytic 3 A dim (residueRestriction K L s)).val = 1) →
          H ≤ (geo7Rep W.variety e).ker) := by
  obtain ⟨w, act, test⟩ := matrixKernelNative6 analytic A dim P W D
    cover π localMap nat eff cmp ua ub b left right e
  refine ⟨w, act, fun H => ⟨(test H).1.trans ?_, (test H).2⟩⟩
  constructor
  · intro fixed s hs n x
    obtain ⟨q, hq⟩ := (geometricQuot473 W.variety 3 n analytic).surjective x
    revert hq
    refine Quotient.inductionOn q ?_
    intro y hy
    have hv : (y.val n).val = x.val :=
      congrArg (fun a : division W.variety.Points (3^n) => a.val) hy
    rw [← hv]
    exact congrArg (fun a : geometricTate W.variety 3 => (a.val n).val) (fixed s hs y)
  · intro levels s hs x
    apply Subtype.ext
    funext n
    exact Subtype.ext (levels s hs n (geometricQuot473 W.variety 3 n analytic (QuotientAddGroup.mk x)))

end Q473Plus.Effect.RankTables

