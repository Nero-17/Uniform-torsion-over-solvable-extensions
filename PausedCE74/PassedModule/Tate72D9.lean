import B9
import TateGeo46
import IRigidGeometricQuot
open CategoryTheory
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix

theorem fiber_kernel72D9 {g : ℕ} (analytic : GeometricUniformisation)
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
        (∀ s : Gal L, s ∈ τ.ker ↔ ∀ y : geometricTate W.variety 3,
          primaryGaloisRep W.variety 3 s y = y) ∧
        ∀ s : Gal L, s ∈ τ.ker →
      ∀ i j : Fin r, ∀ y : division W.variety.Points 3,
        y.val = s • (e (Pi.single i 1)).val →
        geo89Incl (AlgebraicClosure L) 3 (geo72Pair P W 3 b y (e (Pi.single j 1))) =
        geo89Incl (AlgebraicClosure L) 3
          (geo72Pair P W 3 b (e (Pi.single i 1)) (e (Pi.single j 1))) := by
  obtain ⟨w, τ, hw, eval, _⟩ := fiber_restricted_image66B9 (p := 3)
    analytic A dim P W i law b left right e
  have ker (s : Gal L) : s ∈ τ.ker ↔ ∀ y : geometricTate W.variety 3,
      primaryGaloisRep W.variety 3 s y = y := by
    change τ s = 1 ↔ _
    constructor
    · intro h y
      apply w.injective
      rw [hw, h]
      exact Matrix.one_mulVec _
    · intro h
      apply Subtype.ext
      apply Units.ext
      have he (x : FourPairs (Fin (2*g)) → ℤ_[3]) :
        (τ s).val.val *ᵥ x = (1 : Matrix _ _ ℤ_[3]) *ᵥ x := by
        obtain ⟨y, rfl⟩ := w.surjective x
        rw [Matrix.one_mulVec]
        exact (hw s y).symm.trans (congrArg w (h y))
      apply Matrix.ext_of_mulVec_single
      intro j
      exact he _
  refine ⟨w, τ, hw, eval, ker, ?_⟩
  intro s hs
  apply (geo93_galois_fixed P W b left right e s).mp
  have sur : Function.Surjective (torsionPoint46 (p := 3) W.variety 1) := by
    intro y
    obtain ⟨q, rfl⟩ := (geometricQuot473 W.variety 3 1 analytic).surjective y
    refine Quotient.inductionOn q ?_
    intro z
    exact ⟨z, rfl⟩
  intro x
  obtain ⟨y, hy⟩ := sur ⟨x.val, by simpa using x.property⟩
  have hv : (y.val 1).val = x.val :=
    congrArg (fun a : division W.variety.Points (3^1) => a.val) hy
  rw [← hv]
  exact congrArg (fun a : geometricTate W.variety 3 => (a.val 1).val) ((ker s).mp hs y)

end Q473Plus.Effect.RankTables


