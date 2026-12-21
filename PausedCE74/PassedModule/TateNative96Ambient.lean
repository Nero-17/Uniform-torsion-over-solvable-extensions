import TateNative95Iso
import TateNative95Map
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix Q473Plus.Cad.Fiber7

theorem actualAmbient96 {g : ℕ} (analytic : GeometricUniformisation)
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
        (∀ s : Gal L, s ∈ E.fixingSubgroup ↔
          ∀ x : division A.Points 3, (show Gal K from residueRestriction K L s) • x.val = x.val) ∧
        (∀ (r n : ℕ) (e : (Fin r → ZMod 3) ≃+ ↥(division W.variety.Points 3))
          (b : (Fin n → ZMod 3) ≃+ ↥(division A.Points 3)),
          (geo7Rep W.variety e).ker =
            (geo7Rep A b).ker.comap (show Gal L →* Gal K from residueRestriction K L)) ∧
        (∀ (n : ℕ) (b : (Fin n → ZMod 3) ≃+ ↥(division A.Points 3)) (s t : Gal L),
          restrictNative7 E stable s = restrictNative7 E stable t ↔
            geo7Rep A b (residueRestriction K L s) = geo7Rep A b (residueRestriction K L t)) ∧
        (∀ (n : ℕ) (b : (Fin n → ZMod 3) ≃+ ↥(division A.Points 3)),
          ∃ f : (E ≃ₐ[L] E) ≃* ((geo7Rep A b).comp (show Gal L →* Gal K from residueRestriction K L)).range,
            ∀ s : Gal L, f (restrictNative7 E stable s) =
              ((geo7Rep A b).comp (show Gal L →* Gal K from residueRestriction K L)).rangeRestrict s) ∧
        (∀ (n : ℕ) (b : (Fin n → ZMod 3) ≃+ ↥(division A.Points 3)),
          ∃ f : (E ≃ₐ[L] E) ≃* ((geo7Rep A b).comp (show Gal L →* Gal K from residueRestriction K L)).range,
            (∀ s : Gal L, f (restrictNative7 E stable s) = ((geo7Rep A b).comp (show Gal L →* Gal K from residueRestriction K L)).rangeRestrict s) ∧
            ∀ J : Subgroup (Gal L),
              (J.map (show Gal L →* (E ≃ₐ[L] E) from restrictNative7 E stable)).map (((geo7Rep A b).comp (show Gal L →* Gal K from residueRestriction K L)).range.subtype.comp f.toMonoidHom) =
                J.map ((geo7Rep A b).comp (show Gal L →* Gal K from residueRestriction K L)) ∧
              ∀ τ, (f τ).val ∈ J.map ((geo7Rep A b).comp (show Gal L →* Gal K from residueRestriction K L)) ↔ τ ∈ J.map (show Gal L →* (E ≃ₐ[L] E) from restrictNative7 E stable)) ∧
        ∀ (p : ℕ) [Fact p.Prime],
          ∃ w : geometricTate W.variety p ≃ₗ[ℤ_[p]] (FourPairs (Fin (2*g)) → ℤ_[p]),
            ∀ s : Gal L, ∀ y, w (primaryGaloisRep W.variety p s y) =
              (zarhinAction analytic p A dim (residueRestriction K L s)).val *ᵥ w y := by
  obtain ⟨E, fin, deg, stable, frame, base, kernels, same, iso, act⟩ :=
    actualIso95 analytic A dim P W D cover π localMap nat eff cmp ua ub
  refine ⟨E, fin, deg, stable, frame, base, kernels, same, iso, ?_, act⟩
  intro n b
  obtain ⟨f, hf⟩ := iso n b
  let q := (show Gal L →* (E ≃ₐ[L] E) from restrictNative7 E stable)
  let ρ := ((geo7Rep A b).comp (show Gal L →* Gal K from residueRestriction K L))
  refine ⟨f, hf, ?_⟩
  intro J
  have ambient (s : Gal L) : (f (q s)).val = ρ s := congrArg Subtype.val (hf s)
  constructor
  · apply SetLike.ext
    intro y
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨s, hs, (ambient s).symm⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨q s, ⟨s, hs, rfl⟩, ambient s⟩
  · intro τ
    constructor
    · rintro ⟨s, hs, he⟩
      exact ⟨s, hs, f.injective (Subtype.ext ((ambient s).trans he))⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, hs, (ambient s).symm⟩
end Q473Plus.Effect.RankTables
