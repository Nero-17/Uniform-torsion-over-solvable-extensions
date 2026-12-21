import B9
import TateGeo46
import IRigidGeometricQuot
open CategoryTheory
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix

theorem fiber_mod_three76E9 {g : ℕ} (analytic : GeometricUniformisation)
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (A : AbelianVariety K) (dim : A.dim = 8*g)
    {X Y : AbelianVariety L} (P : BinaryProduct X Y) (W : FinitePower P.variety 4)
    (i : W.variety.obj ≅ (Over.pullback (residueSpecMap K L)).obj A.obj)
    (law : ∀ T (x y : W.variety.sections T), fiberSections52A1 A W.variety i T (x + y) =
      fiberSections52A1 A W.variety i T x + fiberSections52A1 A W.variety i T y)
    (b : ↥(division X.Points 3) →+ ↥(division Y.Points 3) →+
      Additive (rootsOfUnity 3 (AlgebraicClosure L)))
    (left : ∀ a, (∀ d, b a d = 0) → a = 0)
    (right : ∀ d, (∀ a, b a d = 0) → d = 0)
    {r : ℕ} (e : (Fin r → ZMod 3) ≃+ ↥(division W.variety.Points 3))
    :
    ∃ w : geometricTate W.variety 3 ≃ₗ[ℤ_[3]] (FourPairs (Fin (2*g)) → ℤ_[3]),
      ∃ τ : Gal L →* (zarhinAction analytic 3 A dim).range,
        (∀ s : Gal L, ∀ y, w (primaryGaloisRep W.variety 3 s y) =
          (τ s).val.val *ᵥ w y) ∧
        (∀ s : Gal L, (τ s).val = zarhinAction analytic 3 A dim (residueRestriction K L s)) ∧
        ∀ s : Gal L,
          (∀ y : geometricTate W.variety 3,
            (geometricQuot473 W.variety 3 1 analytic).symm
              (torsionPoint46 W.variety 1 (w.symm ((τ s).val.val *ᵥ w y))) =
            (geometricQuot473 W.variety 3 1 analytic).symm
              (torsionPoint46 W.variety 1 y)) ↔
      ∀ i j : Fin r, ∀ y : division W.variety.Points 3,
        y.val = s • (e (Pi.single i 1)).val →
        geo89Incl (AlgebraicClosure L) 3 (geo72Pair P W 3 b y (e (Pi.single j 1))) =
        geo89Incl (AlgebraicClosure L) 3
          (geo72Pair P W 3 b (e (Pi.single i 1)) (e (Pi.single j 1))) := by
  obtain ⟨w, τ, hw, eval, _⟩ := fiber_restricted_image66B9 (p := 3)
    analytic A dim P W i law b left right e
  refine ⟨w, τ, hw, eval, ?_⟩
  intro s
  rw [← geo93_galois_fixed P W b left right e s]
  have step (y : geometricTate W.variety 3) :
      w.symm ((τ s).val.val *ᵥ w y) = primaryGaloisRep W.variety 3 s y :=
    (congrArg w.symm (hw s y).symm).trans (w.symm_apply_apply _)
  constructor
  · intro h x
    have sur : Function.Surjective (torsionPoint46 (p := 3) W.variety 1) := by
      intro z
      obtain ⟨q, rfl⟩ := (geometricQuot473 W.variety 3 1 analytic).surjective z
      refine Quotient.inductionOn q ?_
      intro y
      exact ⟨y, rfl⟩
    obtain ⟨y, hy⟩ := sur ⟨x.val, by simpa using x.property⟩
    have hv : (y.val 1).val = x.val :=
      congrArg (fun a : division W.variety.Points (3^1) => a.val) hy
    have he := (geometricQuot473 W.variety 3 1 analytic).symm.injective (h y)
    rw [step] at he
    rw [← hv]
    exact congrArg (fun a : division W.variety.Points (3^1) => a.val) he
  · intro h y
    rw [step]
    apply congrArg (geometricQuot473 W.variety 3 1 analytic).symm
    apply Subtype.ext
    have killed : (3 ^ 1 : ℕ) • (y.val 1).val = 0 := (torsionPoint46 (p := 3) W.variety 1 y).property
    rw [pow_one] at killed
    exact h ⟨(y.val 1).val, killed⟩

end Q473Plus.Effect.RankTables
