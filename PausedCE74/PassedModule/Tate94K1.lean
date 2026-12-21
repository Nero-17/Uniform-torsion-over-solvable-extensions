import Tate94J1
open CategoryTheory
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix

theorem fiber_frame_image94K1 {g p : ℕ} [Fact p.Prime] (analytic : GeometricUniformisation)
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (A : AbelianVariety K) (dim : A.dim = 8*g)
    {X Y : AbelianVariety L} (P : BinaryProduct X Y) (W : FinitePower P.variety 4)
    (D : PullbackModel A (residueSpecMap K L)) (f : GroundMap W.variety D.variety)
    (data : ∀ T, ∃ (U V : Type) (δ : D.variety.sections T ≃ U)
      (β : U ≃ W.variety.sections T) (δ' : D.variety.sections T ≃ V)
      (β' : V ≃ W.variety.sections T) (r : U ≃ V),
      (∀ u, β' (r u) = β u) ∧ (∀ x, δ' x = r (δ x)) ∧
      (∀ y, D.eval T (f.app T y) =
        fiberSections52A1 A D.variety (canonicalArrow144 D) T (δ'.symm (β'.symm y)))) 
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
  obtain ⟨bij, j, hj⟩ := comparisonIso94J1 D f data
  refine ⟨j, hj, ?_, fiber_frame_image143 (p := p) analytic A dim P W D f bij b left right e⟩
  rw [← hj, ← Category.assoc, j.inv_hom_id, Category.id_comp]

end Q473Plus.Effect.RankTables
