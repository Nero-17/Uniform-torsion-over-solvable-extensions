import TateNative13Split
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix Q473Plus.Cad.Fiber7

private theorem restrictionIffNative20 {G B C : Type} [Group G] [Group B] [Group C]
    (q : G →* B) (ρ : G →* C) (hk : q.ker = ρ.ker) (σ τ : G) :
    q σ = q τ ↔ ρ σ = ρ τ := by
  have test : σ⁻¹ * τ ∈ q.ker ↔ σ⁻¹ * τ ∈ ρ.ker := by rw [hk]
  simpa only [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] using test

theorem zarhinFrameNative20 {g : ℕ} (analytic : GeometricUniformisation)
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
          (restrictNative7 E stable σ = restrictNative7 E stable τ ↔
            geo7Rep W.variety e σ = geo7Rep W.variety e τ) ∧
          ((zarhinAction analytic 3 A dim (residueRestriction K L σ)).val =
            (zarhinAction analytic 3 A dim (residueRestriction K L τ)).val →
              geo7Rep W.variety e σ = geo7Rep W.variety e τ) := by
  obtain ⟨E, fin, fixed, stable, hk, agree⟩ := zarhinSplittingNative13 analytic A dim P W D
    cover π localMap nat eff cmp ua ub b left right e
  refine ⟨E, fin, fixed, stable, hk, ?_⟩
  intro σ τ
  have test := restrictionIffNative20 (restrictNative7 E stable)
    (geo7Rep W.variety e) hk σ τ
  exact ⟨test, fun h => test.mp (agree σ τ h)⟩

end Q473Plus.Effect.RankTables
