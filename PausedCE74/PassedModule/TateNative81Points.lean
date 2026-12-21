import TateNative65Full
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix Q473Plus.Cad.Fiber7

theorem actualPointStabilizers81 {g : ℕ} (analytic : GeometricUniformisation)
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
            (⨅ v, (H v).comap (restrictNative7 E stable)) = E.fixingSubgroup) ∧
        ∀ (p : ℕ) [Fact p.Prime],
          ∃ w : geometricTate W.variety p ≃ₗ[ℤ_[p]] (FourPairs (Fin (2*g)) → ℤ_[p]),
            ∀ s : Gal L, ∀ y, w (primaryGaloisRep W.variety p s y) =
              (zarhinAction analytic p A dim (residueRestriction K L s)).val *ᵥ w y := by
  obtain ⟨E, fin, deg, stable, frame, act⟩ :=
    fullFrame65 analytic A dim P W D cover π localMap nat eff cmp ua ub
  refine ⟨E, fin, deg, stable, ?_, act⟩
  intro r e
  obtain ⟨fixed, f, hf⟩ := frame r e
  let H := fun v : Fin r → ZMod 3 =>
    (MulAction.stabilizer (Equiv.Perm (Fin r → ZMod 3)) v).comap
      ((geo7Rep W.variety e).range.subtype.comp f.toMonoidHom)
  have point (v : Fin r → ZMod 3) (σ : Gal L) :
      restrictNative7 E stable σ ∈ H v ↔ geo7Rep W.variety e σ v = v := by
    change (f (restrictNative7 E stable σ)).val v = v ↔ _
    exact Iff.of_eq (congrArg (fun z : (geo7Rep W.variety e).range => z.val v = v) (hf σ))
  have actual (v : Fin r → ZMod 3) (σ : Gal L) :
      restrictNative7 E stable σ ∈ H v ↔ σ • (e v).val = (e v).val := by
    rw [point, ← geo7_apply W.variety e σ v]
    exact ⟨fun h => congrArg (fun w => (e w).val) h,
      fun h => e.injective (Subtype.ext h)⟩
  refine ⟨fixed, H, actual, ?_, ?_, ?_⟩
  · intro v
    have eq : {σ : Gal L | restrictNative7 E stable σ ∈ H v} =
        {σ : Gal L | σ • (e v).val = (e v).val} := Set.ext (actual v)
    rw [eq]
    exact W.variety.point_stabilizer_isOpen (e v).val
  · intro J v
    constructor
    · intro h σ hs
      exact (actual v σ).mp (h ⟨σ, hs, rfl⟩)
    · intro h
      rintro _ ⟨σ, hs, rfl⟩
      exact (actual v σ).mpr (h σ hs)
  · rw [fixed]
    apply SetLike.ext
    intro σ
    rw [Subgroup.mem_iInf]
    change (∀ v, restrictNative7 E stable σ ∈ H v) ↔ geo7Rep W.variety e σ = 1
    constructor
    · intro h
      exact Equiv.ext (fun v => (point v σ).mp (h v))
    · intro h v
      apply (point v σ).mpr
      rw [h]
      rfl

end Q473Plus.Effect.RankTables
