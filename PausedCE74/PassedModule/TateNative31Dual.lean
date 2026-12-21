import TateNative30Stabilizer
import TateGeo87
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix Q473Plus.Cad.Fiber7

private theorem dualTest31 {L : Type} [Field L] [NumberField L]
    (analytic : GeometricUniformisation) (X Y : AbelianVariety L)
    (d : ↥(division Y.Points 3) ≃+ (↥(division X.Points 3) →+
      Additive (rootsOfUnity 3 (AlgebraicClosure L)))) :
    ∃ b : ↥(division X.Points 3) →+ ↥(division Y.Points 3) →+
        Additive (rootsOfUnity 3 (AlgebraicClosure L)),
      (∀ x y, b x y = d y x) ∧ (∀ x, (∀ y, b x y = 0) → x = 0) ∧
      (∀ y, (∀ x, b x y = 0) → y = 0) := by
  let b := d.toAddMonoidHom.flip
  refine ⟨b, fun _ _ => rfl, ?_, ?_⟩
  · intro x hx
    have card : Nat.card (Additive (rootsOfUnity 3 (AlgebraicClosure L))) = 3 := by
      change Nat.card (rootsOfUnity 3 (AlgebraicClosure L)) = 3
      simpa only [pow_one] using geo87Card L 3 1
    obtain ⟨l⟩ := geo74Cyclic card (by
      intro z
      change z.toMul ^ (3 : ℕ) = 1
      apply Subtype.ext
      exact z.toMul.property)
    let a := (geo12Frame X analytic).symm
    apply a.injective
    rw [map_zero]
    funext i
    let p : ↥(division X.Points 3) →+ ZMod 3 :=
      { toFun := fun z => a z i
        map_zero' := by simp
        map_add' := by intro z w; rw [map_add]; rfl }
    obtain ⟨y, hy⟩ := d.surjective (l.symm.toAddMonoidHom.comp p)
    have hz : d y x = 0 := hx y
    rw [hy] at hz
    change l.symm (a x i) = 0 at hz
    exact l.symm.injective (hz.trans (map_zero l.symm).symm)
  · intro y hy
    apply d.injective
    rw [map_zero]
    exact AddMonoidHom.ext (fun x => hy x)

theorem zarhinDualNative31 {g : ℕ} (analytic : GeometricUniformisation)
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
    (d : ↥(division Y.Points 3) ≃+ (↥(division X.Points 3) →+
      Additive (rootsOfUnity 3 (AlgebraicClosure L))))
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
  obtain ⟨b, _, left, right⟩ := dualTest31 analytic X Y d
  exact zarhinStabilizerNative30 analytic A dim P W D cover π localMap nat eff cmp ua ub b left right e

end Q473Plus.Effect.RankTables
