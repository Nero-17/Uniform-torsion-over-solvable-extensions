import Tate94K1
open CategoryTheory
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix

theorem fiber_frame_image98L1 {g p : ℕ} [Fact p.Prime] (analytic : GeometricUniformisation)
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (A : AbelianVariety K) (dim : A.dim = 8*g)
    {X Y : AbelianVariety L} (P : BinaryProduct X Y) (W : FinitePower P.variety 4)
    (D : PullbackModel A (residueSpecMap K L)) (f : GroundMap W.variety D.variety)
    (cover : ∀ T, ∃ (S R : _) (u : S ⟶ T) (a b : R ⟶ S) (U : Type)
        (δ : D.variety.sections S ≃ U) (β : U ≃ W.variety.sections S),
      Function.Injective (D.variety.restrict u) ∧
      Function.Injective (W.variety.restrict u) ∧
      (∀ z : W.variety.sections S, W.variety.restrict a z = W.variety.restrict b z →
        ∃ y, W.variety.restrict u y = z) ∧
      (∀ x, W.variety.restrict a (β (δ (D.variety.restrict u x))) =
        W.variety.restrict b (β (δ (D.variety.restrict u x)))) ∧
      (∀ y, β (δ (D.variety.restrict u (f.app T y))) = W.variety.restrict u y))
    (b : ↥(division X.Points 3) →+ ↥(division Y.Points 3) →+
      Additive (rootsOfUnity 3 (AlgebraicClosure L)))
    (left : ∀ a, (∀ d, b a d = 0) → a = 0)
    (right : ∀ d, (∀ a, b a d = 0) → d = 0)
    {r : ℕ} (e : (Fin r → ZMod 3) ≃+ ↥(division W.variety.Points 3))
    :
    ∃ j : W.variety.obj ≅ D.variety.obj,
      (j.hom ≫ (canonicalArrow144 D).hom =
        (overChange A (residueSpecMap K L) W.variety.obj).symm
          (D.eval W.variety.obj (f.app W.variety.obj (𝟙 W.variety.obj)))) ∧
      (j.inv ≫ (overChange A (residueSpecMap K L) W.variety.obj).symm
          (D.eval W.variety.obj (f.app W.variety.obj (𝟙 W.variety.obj))) =
        (canonicalArrow144 D).hom) ∧
    ∃ w : geometricTate W.variety p ≃ₗ[ℤ_[p]] (FourPairs (Fin (2*g)) → ℤ_[p]),
      (∀ s : Gal L, ∀ y, w (primaryGaloisRep W.variety p s y) =
        (zarhinAction analytic p A dim (residueRestriction K L s)).val *ᵥ w y) ∧
      (∀ s : Gal L, zarhinAction analytic p A dim (residueRestriction K L s) ∈
        (zarhinAction analytic p A dim).range) ∧
      ∀ s : Gal L, ((∀ x : division A.Points 3,
      (show Gal K from residueRestriction K L s) • x.val =
        x.val) ↔
      ∀ i j : Fin r, ∀ y : division W.variety.Points 3,
        y.val = s • (e (Pi.single i 1)).val →
        geo89Incl (AlgebraicClosure L) 3 (geo72Pair P W 3 b y (e (Pi.single j 1))) =
        geo89Incl (AlgebraicClosure L) 3
          (geo72Pair P W 3 b (e (Pi.single i 1)) (e (Pi.single j 1)))) := by
  refine fiber_frame_image94K1 (p := p) analytic A dim P W D f ?_ b left right e
  intro T
  obtain ⟨S, R, u, a, c, U, δ, β, sepD, sepW, glue, overlap, localEq⟩ := cover T
  choose g hg using fun x => glue _ (overlap x)
  have leftInv (y : W.variety.sections T) : g (f.app T y) = y := by
    apply sepW
    exact (hg (f.app T y)).trans (localEq y)
  have rightInv (x : D.variety.sections T) : f.app T (g x) = x := by
    apply sepD
    apply δ.injective
    apply β.injective
    exact (localEq (g x)).trans (hg x)
  let comparison : D.variety.sections T ≃ W.variety.sections T :=
    ⟨g, f.app T, rightInv, leftInv⟩
  refine ⟨D.variety.sections T, D.variety.sections T, Equiv.refl _, comparison,
    Equiv.refl _, comparison, Equiv.refl _, fun _ => rfl, fun _ => rfl, ?_⟩
  intro y
  rw [canonicalEval144]
  rfl

end Q473Plus.Effect.RankTables
