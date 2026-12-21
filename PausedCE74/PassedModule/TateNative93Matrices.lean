import TateNative93Levels
import IRigidGeometricQuot
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix Q473Plus.Cad.Fiber7

theorem actualMatrices93 {g : ℕ} (analytic : GeometricUniformisation)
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
    :
    ∃ E : IntermediateField L (AlgebraicClosure L), FiniteDimensional L E ∧
      Module.finrank L E ≤ (3 ^ (2 * A.dim)) ^ (3 ^ (2 * A.dim) : ℕ) ∧
      ∃ stable : ∀ (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)
          (x : AlgebraicClosure L), x ∈ E → σ x ∈ E,
        (∀ (r : ℕ) (e : (Fin r → ZMod 3) ≃+ ↥(division W.variety.Points 3)),
          E.fixingSubgroup = (geo7Rep W.variety e).ker ∧
          ∃ H : (Fin r → ZMod 3) → Subgroup (E ≃ₐ[L] E),
            (∀ v (σ : Gal L), restrictNative7 E stable σ ∈ H v ↔ σ • (e v).val = (e v).val) ∧
            (∀ v, IsOpen {σ : Gal L | restrictNative7 E stable σ ∈ H v}) ∧
            (∀ J : Subgroup (Gal L), ∀ v,
              J.map (restrictNative7 E stable) ≤ H v ↔ ∀ σ ∈ J, σ • (e v).val = (e v).val) ∧
            (⨅ v, (H v).comap (restrictNative7 E stable)) = E.fixingSubgroup ∧
            (∀ (I : Type) [Finite I] (v : I → Fin r → ZMod 3),
              {σ : Gal L | restrictNative7 E stable σ ∈ ⨅ i, H (v i)} =
                ⋂ i, {σ : Gal L | σ • (e (v i)).val = (e (v i)).val} ∧
              IsOpen {σ : Gal L | restrictNative7 E stable σ ∈ ⨅ i, H (v i)}) ∧
            (∀ (n : ℕ) (v : Fin n → Fin r → ZMod 3), Function.Surjective v →
              (⨅ i, (H (v i)).comap (restrictNative7 E stable)) = E.fixingSubgroup) ∧
            (∀ (n : ℕ) (v : Fin n → Fin r → ZMod 3), Function.Surjective v →
              (⨅ i, (H (v i)).comap (restrictNative7 E stable)) = (geo7Rep W.variety e).ker ∧
              ∀ σ : Gal L,
                (geo7Rep W.variety e σ = 1 ↔ ∀ i, restrictNative7 E stable σ ∈ H (v i)) ∧
                (geo7Rep W.variety e σ = 1 ↔
                  ∀ x : ↥(division W.variety.Points 3), σ • x.val = x.val))) ∧
        ∀ (p : ℕ) [Fact p.Prime],
          ∃ w : geometricTate W.variety p ≃ₗ[ℤ_[p]] (FourPairs (Fin (2*g)) → ℤ_[p]),
            (∀ s : Gal L, ∀ y, w (primaryGaloisRep W.variety p s y) =
              (zarhinAction analytic p A dim (residueRestriction K L s)).val *ᵥ w y) ∧
            (∀ (m : ℕ) y, (∃ x : geometricTate W.variety p, y = (p ^ m : ℕ) • x) ↔
              ∃ z : FourPairs (Fin (2*g)) → ℤ_[p], w y = (p ^ m : ℕ) • z) ∧
            (∀ (m : ℕ) y y', (∃ x : geometricTate W.variety p, y - y' = (p ^ m : ℕ) • x) ↔
              ∃ z : FourPairs (Fin (2*g)) → ℤ_[p], w y - w y' = (p ^ m : ℕ) • z) ∧
            ∀ J : Subgroup (Gal L),
              (∀ s ∈ J, (zarhinAction analytic p A dim (residueRestriction K L s)).val = 1) ↔
              ∀ s ∈ J, ∀ n : ℕ, ∀ x : ↥(division W.variety.Points (p^n)), s • x.val = x.val := by
  obtain ⟨E, fin, deg, stable, frame, act⟩ :=
    actualLevels93 analytic A dim P W D cover π localMap nat eff cmp ua ub
  refine ⟨E, fin, deg, stable, frame, ?_⟩
  intro p hp
  obtain ⟨w, hw, div, diff, levels⟩ := act p
  refine ⟨w, hw, div, diff, ?_⟩
  classical
  intro J
  refine Iff.trans ?_ (levels J)
  constructor
  · intro h s hs y
    apply w.injective
    rw [hw, h s hs, Matrix.one_mulVec]
  · intro h s hs
    have fix (v : FourPairs (Fin (2*g)) → ℤ_[p]) :
        (zarhinAction analytic p A dim (residueRestriction K L s)).val *ᵥ v = v := by
      obtain ⟨y, rfl⟩ := w.surjective v
      exact (hw s y).symm.trans (congrArg w (h s hs y))
    apply Matrix.ext
    intro i j
    have hij := congrFun (fix (Pi.single j 1)) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using hij

end Q473Plus.Effect.RankTables
