import TateNative38Model
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix Q473Plus.Cad.Fiber7

private theorem imageEquiv42 {G B C : Type} [Group G] [Group B] [Group C]
    (q : G →* B) (ρ : G →* C) (hk : q.ker = ρ.ker) :
    ∃ f : q.range ≃* ρ.range, ∀ s, f (q.rangeRestrict s) = ρ.rangeRestrict s := by
  classical
  have same (s t : G) : q s = q t ↔ ρ s = ρ t := by
    have test : s⁻¹ * t ∈ q.ker ↔ s⁻¹ * t ∈ ρ.ker := by rw [hk]
    simpa only [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] using test
  let f : q.range → ρ.range := fun x => ρ.rangeRestrict (Classical.choose x.property)
  have rep (s : G) : f (q.rangeRestrict s) = ρ.rangeRestrict s := by
    apply Subtype.ext
    exact (same _ s).mp (Classical.choose_spec (q.rangeRestrict s).property)
  have lift (x : q.range) : ∃ s, q.rangeRestrict s = x := by
    obtain ⟨s, hs⟩ := x.property
    exact ⟨s, Subtype.ext hs⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y he
      obtain ⟨s, rfl⟩ := lift x
      obtain ⟨t, rfl⟩ := lift y
      rw [rep, rep] at he
      exact Subtype.ext ((same s t).mpr (congrArg Subtype.val he))
    · intro y
      obtain ⟨s, hs⟩ := y.property
      exact ⟨q.rangeRestrict s, (rep s).trans (Subtype.ext hs)⟩
  refine ⟨{ Equiv.ofBijective f bij with map_mul' := ?_ }, rep⟩
  intro x y
  obtain ⟨s, rfl⟩ := lift x
  obtain ⟨t, rfl⟩ := lift y
  change f (q.rangeRestrict s * q.rangeRestrict t) = f _ * f _
  rw [← map_mul, rep, rep, rep, map_mul]

theorem allFramesNative42 {g : ℕ} (analytic : GeometricUniformisation)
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
          ∃ f : (restrictNative7 E stable).range ≃* (geo7Rep W.variety e).range,
            ∀ s, f ((restrictNative7 E stable).rangeRestrict s) =
              (geo7Rep W.variety e).rangeRestrict s) ∧
        ∀ (p : ℕ) [Fact p.Prime],
          ∃ w : geometricTate W.variety p ≃ₗ[ℤ_[p]] (FourPairs (Fin (2*g)) → ℤ_[p]),
            ∀ s : Gal L, ∀ y, w (primaryGaloisRep W.variety p s y) =
              (zarhinAction analytic p A dim (residueRestriction K L s)).val *ᵥ w y := by
  obtain ⟨U, hu, _, _⟩ := localAllLevelsNative31 A P W D cover π localMap nat eff cmp ua ub
  obtain ⟨E, fin, deg, fixed, stable, hk, _⟩ := actualSplittingNative8 W.variety analytic
  have card : Nat.card ↥(division W.variety.Points 3) = 3 ^ (2 * A.dim) := by
    rw [← hu, Nat.card_congr (residueLevel138 U 3).toEquiv,
      Nat.card_congr (geo12Frame A analytic).symm.toEquiv]
    change Nat.card (Fin (2 * A.dim) → ZMod 3) = _
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [card] at deg
  refine ⟨E, fin, deg, stable, ?_, ?_⟩
  · intro r e
    have eq : (geo7Rep W.variety (geo12Frame W.variety analytic)).ker =
        (geo7Rep W.variety e).ker := by rw [geo7_kernel, geo7_kernel]
    exact ⟨fixed.trans eq, imageEquiv42 (restrictNative7 E stable)
      (geo7Rep W.variety e) (hk.trans eq)⟩
  · intro p hp
    exact Q473Plus.pullback_action85 (p := p) analytic A dim D W.variety
      (sectionComparison137 D U W.variety hu).val (sectionComparison137 D U W.variety hu).property

end Q473Plus.Effect.RankTables
