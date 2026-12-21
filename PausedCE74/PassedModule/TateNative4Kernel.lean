import TateNative1
import TateGeo143
import TateGeo7
import TateGeo46
import IRigidGeometricQuot
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix Q473Plus.Cad.Fiber7

theorem descentKernelNative4 {g : ℕ} (analytic : GeometricUniformisation)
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
      (∀ s : Gal L, ∀ v, w.symm ((zarhinAction analytic 3 A dim
        (residueRestriction K L s)).val *ᵥ v) =
        primaryGaloisRep W.variety 3 s (w.symm v)) ∧
      ∀ H : Subgroup (Gal L),
        ((∀ s ∈ H, ∀ v, (zarhinAction analytic 3 A dim
          (residueRestriction K L s)).val *ᵥ v = v) ↔
          ∀ s ∈ H, ∀ x, primaryGaloisRep W.variety 3 s x = x) ∧
        ((∀ s ∈ H, ∀ x, primaryGaloisRep W.variety 3 s x = x) →
          H ≤ (geo7Rep W.variety e).ker) := by
  obtain ⟨w, act, _, _⟩ := descentActionNative1 (p := 3) analytic A dim P W D
    cover π localMap nat eff cmp ua ub b left right e
  have back (s : Gal L) (v : FourPairs (Fin (2*g)) → ℤ_[3]) :
      w.symm ((zarhinAction analytic 3 A dim (residueRestriction K L s)).val *ᵥ v) =
        primaryGaloisRep W.variety 3 s (w.symm v) := by
    apply w.injective
    rw [w.apply_symm_apply, act, w.apply_symm_apply]
  refine ⟨w, act, back, ?_⟩
  intro H
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h s hs x
    apply w.injective
    rw [act, h s hs]
  · intro h s hs v
    apply w.symm.injective
    rw [back, h s hs]
  · intro h s hs
    rw [geo7_kernel, metric_marking_fixed W.variety 3 e s]
    intro z
    have sur : Function.Surjective (torsionPoint46 (p := 3) W.variety 1) := by
      intro y
      obtain ⟨q, rfl⟩ := (geometricQuot473 W.variety 3 1 analytic).surjective y
      refine Quotient.inductionOn q ?_
      intro t
      exact ⟨t, rfl⟩
    obtain ⟨y, hy⟩ := sur ⟨(e z).val, by simpa using (e z).property⟩
    have hv : (y.val 1).val = (e z).val :=
      congrArg (fun a : division W.variety.Points (3^1) => a.val) hy
    rw [← hv]
    exact congrArg (fun a : geometricTate W.variety 3 => (a.val 1).val) (h s hs y)

end Q473Plus.Effect.RankTables

