import TateNative20Frame
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix Q473Plus.Cad.Fiber7

theorem zarhinPolarizedNative23 {g : ℕ} (analytic : GeometricUniformisation)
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
        ∀ s : Gal L, (s ∈ (restrictNative7 E stable).ker ↔
      ∀ i j : Fin r, ∀ y : division W.variety.Points 3,
        y.val = s • (e (Pi.single i 1)).val →
        geo89Incl (AlgebraicClosure L) 3 (geo72Pair P W 3 b y (e (Pi.single j 1))) =
        geo89Incl (AlgebraicClosure L) 3
          (geo72Pair P W 3 b (e (Pi.single i 1)) (e (Pi.single j 1)))) := by
  obtain ⟨w, act, levels⟩ := zarhinLevelsNative12 (p := 3) analytic A dim P W D
    cover π localMap nat eff cmp ua ub b left right e
  obtain ⟨E, fin, fixed, stable, hk, agree⟩ := zarhinFrameNative20 analytic A dim P W D
    cover π localMap nat eff cmp ua ub b left right e
  refine ⟨w, act, E, fin, fixed, stable, hk, ?_, ?_, ?_⟩
  · intro σ τ h
    apply (agree σ τ).1.mpr
    apply (agree σ τ).2
    apply (levels σ τ).mpr
    intro n y
    obtain ⟨q, hq⟩ := (geometricQuot473 W.variety 3 n analytic).surjective y
    revert hq
    refine Quotient.inductionOn q ?_
    intro x hx
    have hv : (x.val n).val = y.val :=
      congrArg (fun z : division W.variety.Points (3^n) => z.val) hx
    rw [← hv]
    exact congrArg (fun z : geometricTate W.variety 3 => (z.val n).val) (h x)
  · intro m f
    exact hk.trans (by rw [geo7_kernel, geo7_kernel])
  · intro s
    have test : s ∈ (restrictNative7 E stable).ker ↔ s ∈ (geo7Rep W.variety e).ker :=
      Iff.of_eq (congrArg (fun H : Subgroup (Gal L) => s ∈ H) hk)
    refine test.trans ?_
    rw [geo7_kernel]
    exact geo93_galois_fixed P W b left right e s

end Q473Plus.Effect.RankTables
