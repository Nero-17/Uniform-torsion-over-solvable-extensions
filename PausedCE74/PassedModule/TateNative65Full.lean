import TateNative42Frames
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix Q473Plus.Cad.Fiber7

theorem restrictionSurjective65 {L : Type} [Field L] [NumberField L]
    (E : IntermediateField L (AlgebraicClosure L))
    (stable : ∀ (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)
      (x : AlgebraicClosure L), x ∈ E → σ x ∈ E) :
    Function.Surjective (restrictNative7 E stable) := by
  intro τ
  refine ⟨τ.liftNormal (AlgebraicClosure L), ?_⟩
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  change τ.liftNormal (AlgebraicClosure L) (algebraMap E (AlgebraicClosure L) x) =
    algebraMap E (AlgebraicClosure L) (τ x)
  exact AlgEquiv.liftNormal_commutes τ (AlgebraicClosure L) x

private theorem fullImage65 {G B C : Type} [Group G] [Group B] [Group C]
    (q : G →* B) (ρ : G →* C) (sur : Function.Surjective q)
    (f : q.range ≃* ρ.range) (hf : ∀ s, f (q.rangeRestrict s) = ρ.rangeRestrict s) :
    ∃ u : B ≃* ρ.range, ∀ s, u (q s) = ρ.rangeRestrict s := by
  let b := MulEquiv.ofBijective q.range.subtype
    (show Function.Bijective q.range.subtype from
      ⟨fun _ _ h => Subtype.ext h, by
        intro x
        obtain ⟨s, hs⟩ := sur x
        exact ⟨q.rangeRestrict s, hs⟩⟩)
  refine ⟨b.symm.trans f, ?_⟩
  intro s
  have h : b.symm (q s) = q.rangeRestrict s := by
    apply b.injective
    rw [MulEquiv.apply_symm_apply]
    rfl
  change f (b.symm (q s)) = _
  rw [h, hf]

theorem fullFrame65 {g : ℕ} (analytic : GeometricUniformisation)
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
          ∃ f : (E ≃ₐ[L] E) ≃* (geo7Rep W.variety e).range,
            ∀ s, f (restrictNative7 E stable s) =
              (geo7Rep W.variety e).rangeRestrict s) ∧
        ∀ (p : ℕ) [Fact p.Prime],
          ∃ w : geometricTate W.variety p ≃ₗ[ℤ_[p]] (FourPairs (Fin (2*g)) → ℤ_[p]),
            ∀ s : Gal L, ∀ y, w (primaryGaloisRep W.variety p s y) =
              (zarhinAction analytic p A dim (residueRestriction K L s)).val *ᵥ w y := by
  obtain ⟨E, fin, deg, stable, frame, act⟩ :=
    allFramesNative42 analytic A dim P W D cover π localMap nat eff cmp ua ub
  refine ⟨E, fin, deg, stable, ?_, act⟩
  intro r e
  obtain ⟨fixed, f, hf⟩ := frame r e
  exact ⟨fixed, fullImage65 (restrictNative7 E stable) (geo7Rep W.variety e)
    (restrictionSurjective65 E stable) f hf⟩

end Q473Plus.Effect.RankTables
