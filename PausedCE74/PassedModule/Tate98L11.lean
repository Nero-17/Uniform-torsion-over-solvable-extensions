import Tate94J11
open CategoryTheory
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix

section
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} (D : PullbackModel A (residueSpecMap K L)) (V : AbelianVariety L)
    (q : ∀ T, V.sections T ≃ D.variety.sections T)
    (law : ∀ T (x y : V.sections T), q T (x + y) = q T x + q T y)
    (natq : ∀ S T (u : S ⟶ T) (x : V.sections T),
      q S (V.restrict u x) = D.variety.restrict u (q T x))

noncomputable def sectionsMapL11
    (hadd : ∀ T (x y : V.sections T), q T (x + y) = q T x + q T y)
    (hnat : ∀ S T (u : S ⟶ T) (x : V.sections T),
      q S (V.restrict u x) = D.variety.restrict u (q T x)) :
    GroundMap V D.variety where
  app T := (show V.sections T ≃+ D.variety.sections T from
    { toEquiv := q T, map_add' := hadd T }).toAddMonoidHom
  natural := by
    intro S T u x
    exact hnat S T u x

noncomputable def sectionsModelL11
    (hadd : ∀ T (x y : V.sections T), q T (x + y) = q T x + q T y)
    (hnat : ∀ S T (u : S ⟶ T) (x : V.sections T),
      q S (V.restrict u x) = D.variety.restrict u (q T x)) :
    PullbackModel A (residueSpecMap K L) where
  variety := V
  eval T := (show V.sections T ≃+ D.variety.sections T from
    { toEquiv := q T, map_add' := hadd T }).trans (D.eval T)
  natural := by
    intro S T u x
    change D.eval S (q S (V.restrict u x)) = _
    rw [hnat S T u x, D.natural] <;> rfl

include law natq in
theorem comparisonL11 (T) (x : V.sections T) :
    (compareF11 D (sectionsModelL11 D V q law natq)).app T x =
      (sectionsMapL11 D V q law natq).app T x := by
  change (D.eval T).symm (D.eval T (q T x)) = q T x
  exact (D.eval T).symm_apply_apply _
end

theorem fiber_frame_imageL11 {g p : ℕ} [Fact p.Prime] (analytic : GeometricUniformisation)
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (A : AbelianVariety K) (dim : A.dim = 8*g)
    {X Y : AbelianVariety L} (P : BinaryProduct X Y) (W : FinitePower P.variety 4)
    (D : PullbackModel A (residueSpecMap K L))
    (q : ∀ T, W.variety.sections T ≃ D.variety.sections T)
    (law : ∀ T (x y : W.variety.sections T), q T (x + y) = q T x + q T y)
    (natq : ∀ S T (u : S ⟶ T) (x : W.variety.sections T),
      q S (W.variety.restrict u x) = D.variety.restrict u (q T x))
    (b : ↥(division X.Points 3) →+ ↥(division Y.Points 3) →+
      Additive (rootsOfUnity 3 (AlgebraicClosure L)))
    (left : ∀ a, (∀ d, b a d = 0) → a = 0)
    (right : ∀ d, (∀ a, b a d = 0) → d = 0)
    {r : ℕ} (e : (Fin r → ZMod 3) ≃+ ↥(division W.variety.Points 3))
    :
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
  exact fiber_frame_imageJ11 analytic A dim P W D
    (sectionsModelL11 D W.variety q law natq) rfl b left right e

end Q473Plus.Effect.RankTables
