import TateNative1
import IRigidGeometricQuot
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix

theorem zarhinLevelsNative12 {g p : ℕ} [Fact p.Prime] (analytic : GeometricUniformisation)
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
    ∃ w : geometricTate W.variety p ≃ₗ[ℤ_[p]] (FourPairs (Fin (2*g)) → ℤ_[p]),
      (∀ s : Gal L, ∀ y, w (primaryGaloisRep W.variety p s y) =
        (zarhinAction analytic p A dim (residueRestriction K L s)).val *ᵥ w y) ∧
      ∀ σ τ : Gal L,
        (zarhinAction analytic p A dim (residueRestriction K L σ)).val =
          (zarhinAction analytic p A dim (residueRestriction K L τ)).val ↔
        ∀ n : ℕ, ∀ y : division W.variety.Points (p^n), σ • y.val = τ • y.val := by
  classical
  obtain ⟨w, act, _, _⟩ := descentActionNative1 (p := p) analytic A dim P W D
    cover π localMap nat eff cmp ua ub b left right e
  refine ⟨w, act, ?_⟩
  intro σ τ
  constructor
  · intro eq n y
    obtain ⟨q, hq⟩ := (geometricQuot473 W.variety p n analytic).surjective y
    revert hq
    refine Quotient.inductionOn q ?_
    intro x hx
    have hv : (x.val n).val = y.val :=
      congrArg (fun z : division W.variety.Points (p^n) => z.val) hx
    have same : primaryGaloisRep W.variety p σ x = primaryGaloisRep W.variety p τ x := by
      apply w.injective
      rw [act, act, eq]
    rw [← hv]
    exact congrArg (fun z : geometricTate W.variety p => (z.val n).val) same
  · intro levels
    have same (x : geometricTate W.variety p) :
        primaryGaloisRep W.variety p σ x = primaryGaloisRep W.variety p τ x := by
      apply Subtype.ext
      funext n
      exact Subtype.ext (levels n (geometricQuot473 W.variety p n analytic (QuotientAddGroup.mk x)))
    have vec (v : FourPairs (Fin (2*g)) → ℤ_[p]) :
        (zarhinAction analytic p A dim (residueRestriction K L σ)).val *ᵥ v =
          (zarhinAction analytic p A dim (residueRestriction K L τ)).val *ᵥ v := by
      obtain ⟨x, rfl⟩ := w.surjective v
      rw [← act, ← act, same x]
    apply Matrix.ext
    intro i j
    have hij := congrFun (vec (Pi.single j 1)) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm] using hij

end Q473Plus.Effect.RankTables
