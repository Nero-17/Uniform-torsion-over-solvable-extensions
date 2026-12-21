import TateNative31Dual
import TateGeo87
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix Q473Plus.Cad.Fiber7

theorem dualByBasis38 {X Y M : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup M]
    {r : ℕ} (ex : (Fin r → ZMod 3) ≃+ X) (ey : (Fin r → ZMod 3) ≃+ Y)
    (l : M ≃+ ZMod 3) (b : X →+ Y →+ M)
    (right : ∀ y, (∀ x, b x y = 0) → y = 0) :
    ∃ d : Y ≃+ (X →+ M), ∀ y x, d y x = b x y := by
  classical
  let ev := fun f : X →+ M => fun i : Fin r => l (f (ex (Pi.single i 1)))
  have sep : Function.Injective ev := by
    intro f g h
    apply AddMonoidHom.ext
    intro x
    obtain ⟨z, rfl⟩ := ex.surjective x
    have expand : z = ∑ i : Fin r, (z i).val • (Pi.single i 1 : Fin r → ZMod 3) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · change z j = (z j).val • ((Pi.single j 1 : Fin r → ZMod 3) j)
        rw [Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      · intro i _ hij
        change (z i).val • ((Pi.single i 1 : Fin r → ZMod 3) j) = 0
        rw [Pi.single_eq_of_ne (Ne.symm hij), smul_zero]
      · simp
    rw [expand, map_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hi : f (ex (Pi.single i 1)) = g (ex (Pi.single i 1)) := l.injective (congrFun h i)
    rw [map_nsmul, map_nsmul, map_nsmul, hi]
  have inj : Function.Injective b.flip := by
    intro y z h
    apply sub_eq_zero.mp
    apply right
    intro x
    rw [map_sub, sub_eq_zero]
    exact congrArg (fun f : X →+ M => f x) h
  have onto := Finite.surjective_of_injective
    (show Function.Injective (fun v => ev (b.flip (ey v))) from
      sep.comp (inj.comp ey.injective))
  have sur : Function.Surjective b.flip := by
    intro f
    obtain ⟨v, hv⟩ := onto (ev f)
    exact ⟨ey v, sep hv⟩
  exact ⟨AddEquiv.ofBijective b.flip ⟨inj, sur⟩, fun _ _ => rfl⟩

theorem zarhinByBasis38 {g : ℕ} (analytic : GeometricUniformisation)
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
    (hdim : X.dim = Y.dim)
    (b : ↥(division X.Points 3) →+ ↥(division Y.Points 3) →+
      Additive (rootsOfUnity 3 (AlgebraicClosure L)))
    (right : ∀ y, (∀ x, b x y = 0) → y = 0)
    {r : ℕ} (e : (Fin r → ZMod 3) ≃+ ↥(division W.variety.Points 3))
    :
    ∃ w : geometricTate W.variety 3 ≃ₗ[ℤ_[3]] (FourPairs (Fin (2*g)) → ℤ_[3]),
      (∀ s : Gal L, ∀ y, w (primaryGaloisRep W.variety 3 s y) =
        (zarhinAction analytic 3 A dim (residueRestriction K L s)).val *ᵥ w y) ∧
    ∃ E : IntermediateField L (AlgebraicClosure L), FiniteDimensional L E ∧
      E.fixingSubgroup = (geo7Rep W.variety e).ker ∧
      ∃ stable : ∀ (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)
          (x : AlgebraicClosure L), x ∈ E → σ x ∈ E,
        (restrictNative7 E stable).ker = (geo7Rep W.variety e).ker ∧
        (∀ σ τ : Gal L, (∀ x : geometricTate W.variety 3,
          primaryGaloisRep W.variety 3 σ x = primaryGaloisRep W.variety 3 τ x) →
          restrictNative7 E stable σ = restrictNative7 E stable τ) ∧
        (∀ (m : ℕ) (f : (Fin m → ZMod 3) ≃+ ↥(division W.variety.Points 3)),
          (restrictNative7 E stable).ker = (geo7Rep W.variety f).ker) ∧
        (restrictNative7 E stable).ker = E.fixingSubgroup ∧
        (∀ H : Subgroup (Gal L),
          (∀ s ∈ H, ∀ x : division A.Points 3,
            (show Gal K from residueRestriction K L s) • x.val = x.val) ↔
          H ≤ E.fixingSubgroup) ∧
        (∀ s ∈ E.fixingSubgroup, ∀ x : division A.Points 3,
          (show Gal K from residueRestriction K L s) • x.val = x.val) := by
  have card : Nat.card (Additive (rootsOfUnity 3 (AlgebraicClosure L))) = 3 := by
    change Nat.card (rootsOfUnity 3 (AlgebraicClosure L)) = 3
    simpa only [pow_one] using geo87Card L 3 1
  obtain ⟨l⟩ := geo74Cyclic card (by
    intro z
    change z.toMul ^ (3 : ℕ) = 1
    apply Subtype.ext
    exact z.toMul.property)
  have ey : Standard X.dim ≃+ ↥(division Y.Points 3) := by
    rw [hdim]
    exact geo12Frame Y analytic
  obtain ⟨d, _⟩ := dualByBasis38 (geo12Frame X analytic) ey l b right
  exact zarhinDualNative31 analytic A dim P W D cover π localMap nat eff cmp ua ub d e

end Q473Plus.Effect.RankTables
