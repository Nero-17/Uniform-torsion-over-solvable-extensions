import TateNative31Model

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix Q473Plus.Cad.Fiber7

theorem modelRestriction38 {g p : ℕ} [Fact p.Prime] (analytic : GeometricUniformisation)
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (A : AbelianVariety K) (dim : A.dim = 8*g)
    (U : PullbackModel A (residueSpecMap K L)) :
    ∃ w : geometricTate U.variety p ≃ₗ[ℤ_[p]] (FourPairs (Fin (2*g)) → ℤ_[p]),
      (∀ s : Gal L, ∀ y, w (primaryGaloisRep U.variety p s y) =
        (zarhinAction analytic p A dim (residueRestriction K L s)).val *ᵥ w y) ∧
    ∃ E : IntermediateField L (AlgebraicClosure L), FiniteDimensional L E ∧
      Module.finrank L E ≤ Nat.card ↥(division U.variety.Points 3) ^ Nat.card ↥(division U.variety.Points 3) ∧
      (∀ (r : ℕ) (e : (Fin r → ZMod 3) ≃+ ↥(division U.variety.Points 3)),
        E.fixingSubgroup = (geo7Rep U.variety e).ker) ∧
      ∀ s : Gal L, s ∈ E.fixingSubgroup ↔
        ∀ x : division A.Points 3, (show Gal K from residueRestriction K L s) • x.val = x.val := by
  obtain ⟨w, act⟩ := Q473Plus.pullback_action85 (p := p) analytic A dim U U.variety
    (compareModel136 U U) (compareModelBijective136 U U (geometricSpec L))
  obtain ⟨E, fin, deg, fixed, _⟩ := actualSplittingNative8 U.variety analytic
  refine ⟨w, act, E, fin, deg, ?_, ?_⟩
  · intro r e
    exact fixed.trans (by rw [geo7_kernel, geo7_kernel])
  · intro s
    have he := Iff.of_eq (congrArg (fun J : Subgroup (Gal L) => s ∈ J) fixed)
    refine he.trans ?_
    rw [geo7_kernel]
    exact (residueFixed138 U s 3).symm

end Q473Plus.Effect.RankTables
