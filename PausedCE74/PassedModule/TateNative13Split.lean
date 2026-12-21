import TateNative12Zarhin
import TateNative8Actual
import IRigidGeometricQuot
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix Q473Plus.Cad.Fiber7

private theorem sameRestrictionNative20 {G B : Type} [Group G] [Group B]
    (q : G →* B) (s t : G) (h : s⁻¹ * t ∈ q.ker) : q s = q t := by
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h
  exact h

theorem zarhinSplittingNative13 {g : ℕ} (analytic : GeometricUniformisation)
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
    ∃ E : IntermediateField L (AlgebraicClosure L), FiniteDimensional L E ∧
      E.fixingSubgroup = (geo7Rep W.variety e).ker ∧
      ∃ stable : ∀ (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)
          (x : AlgebraicClosure L), x ∈ E → σ x ∈ E,
        (restrictNative7 E stable).ker = (geo7Rep W.variety e).ker ∧
        ∀ σ τ : Gal L,
          (zarhinAction analytic 3 A dim (residueRestriction K L σ)).val =
            (zarhinAction analytic 3 A dim (residueRestriction K L τ)).val →
          restrictNative7 E stable σ = restrictNative7 E stable τ := by
  obtain ⟨_, _, eq⟩ := zarhinLevelsNative12 (p := 3) analytic A dim P W D
    cover π localMap nat eff cmp ua ub b left right e
  obtain ⟨E, fin, _, fixed, stable, hk, _⟩ := actualSplittingNative8 W.variety analytic
  have same : (geo7Rep W.variety (geo12Frame W.variety analytic)).ker =
      (geo7Rep W.variety e).ker := by rw [geo7_kernel, geo7_kernel]
  refine ⟨E, fin, fixed.trans same, stable, hk.trans same, ?_⟩
  intro σ τ he
  have first : ∀ y : division W.variety.Points 3, σ • y.val = τ • y.val := by
    intro y
    exact (eq σ τ).mp he 1 ⟨y.val, by
      change ((3 : ℕ)^1) • y.val = 0
      rw [pow_one]
      exact y.property⟩
  have hm : σ⁻¹ * τ ∈ (geo7Rep W.variety e).ker := by
    rw [geo7_kernel]
    intro y
    rw [mul_smul, ← first y, inv_smul_smul]
  have hr : σ⁻¹ * τ ∈ (restrictNative7 E stable).ker := (hk.trans same).symm ▸ hm
  exact sameRestrictionNative20 (restrictNative7 E stable) σ τ hr

end Q473Plus.Effect.RankTables
