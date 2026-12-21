import TateNative23Polarized
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix Q473Plus.Cad.Fiber7

theorem zarhinStabilizerNative30 {g : ℕ} (analytic : GeometricUniformisation)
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
    ∃ E : IntermediateField L (AlgebraicClosure L), FiniteDimensional L E ∧
      E.fixingSubgroup = (geo7Rep W.variety e).ker ∧
      ∃ stable : ∀ (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)
          (x : AlgebraicClosure L), x ∈ E → σ x ∈ E,
        (restrictNative7 E stable).ker = (geo7Rep W.variety e).ker ∧
        (∀ σ τ : Gal L, (∀ x : geometricTate W.variety 3,
          primaryGaloisRep W.variety 3 σ x = primaryGaloisRep W.variety 3 τ x) →
          restrictNative7 E stable σ = restrictNative7 E stable τ) ∧
        (∀ (m : ℕ) (f : (Fin m → ZMod 3) ≃+ ↥(division W.variety.Points 3)),
          (restrictNative7 E stable).ker = (geo7Rep W.variety f).ker) ∧
        (restrictNative7 E stable).ker = E.fixingSubgroup ∧
        (∀ H : Subgroup (Gal L),
          (∀ s ∈ H, ∀ x : division A.Points 3,
            (show Gal K from residueRestriction K L s) • x.val = x.val) ↔
          H ≤ E.fixingSubgroup) ∧
        (∀ s ∈ E.fixingSubgroup, ∀ x : division A.Points 3,
          (show Gal K from residueRestriction K L s) • x.val = x.val) := by
  obtain ⟨w, act, E, fin, fixed, stable, hk, comp, frames, test⟩ :=
    zarhinPolarizedNative23 analytic A dim P W D cover π localMap nat eff cmp ua ub b left right e
  obtain ⟨_, _, _, pairing⟩ := descentActionNative1 (p := 3) analytic A dim P W D
    cover π localMap nat eff cmp ua ub b left right e
  have criterion (H : Subgroup (Gal L)) :
      (∀ s ∈ H, ∀ x : division A.Points 3,
        (show Gal K from residueRestriction K L s) • x.val = x.val) ↔ H ≤ E.fixingSubgroup := by
    have move : (H ≤ (restrictNative7 E stable).ker) ↔ H ≤ E.fixingSubgroup :=
      Iff.of_eq (congrArg (fun J : Subgroup (Gal L) => H ≤ J) (hk.trans fixed.symm))
    refine (pairing H).trans (Iff.trans ?_ move)
    constructor
    · intro h s hs
      exact (test s).mpr (h s hs)
    · intro h s hs
      exact (test s).mp (h hs)
  exact ⟨w, act, E, fin, fixed, stable, hk, comp, frames, hk.trans fixed.symm, criterion,
    (criterion E.fixingSubgroup).mpr le_rfl⟩

end Q473Plus.Effect.RankTables
