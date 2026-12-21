import TateGeo143
import Tate94J2
import TateGeo7
import TateGeo46
import IRigidGeometricQuot
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix

theorem integral_kernel106P10 {g s : ℕ} (analytic : GeometricUniformisation)
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (A : AbelianVariety K) (dim : A.dim = 8*g)
    {X Y : AbelianVariety L} (P : BinaryProduct X Y) (W : FinitePower P.variety 4)
    (D : PullbackModel A (residueSpecMap K L)) (f : GroundMap W.variety D.variety)
    (bij : ∀ T, Function.Bijective (f.app T))
    (dual : ↥(division Y.Points 3) ≃+ (↥(division X.Points 3) →+
      Additive (rootsOfUnity 3 (AlgebraicClosure L))))
    (l : Additive (rootsOfUnity 3 (AlgebraicClosure L)) ≃+ ZMod 3)
    (e : (Fin s → ZMod 3) ≃+ ↥(division W.variety.Points 3)) :
    ∃ w : geometricTate W.variety 3 ≃ₗ[ℤ_[3]] (FourPairs (Fin (2*g)) → ℤ_[3]),
      (∀ σ : Gal L, ∀ y, w (primaryGaloisRep W.variety 3 σ y) =
        (zarhinAction analytic 3 A dim (residueRestriction K L σ)).val *ᵥ w y) ∧
      (∀ σ : Gal L, ∀ x, w.symm
        ((zarhinAction analytic 3 A dim (residueRestriction K L σ)).val *ᵥ x) =
        primaryGaloisRep W.variety 3 σ (w.symm x)) ∧
      ∀ σ : Gal L, σ ∈ (geo7Rep W.variety e).ker ↔
        ∀ x, torsionPoint46 (p := 3) W.variety 1
          (w.symm ((zarhinAction analytic 3 A dim (residueRestriction K L σ)).val *ᵥ x)) =
          torsionPoint46 (p := 3) W.variety 1 (w.symm x) := by
  have right : ∀ d, (∀ a, dualPair66B2 3 dual a d = 0) → d = 0 := by
    intro d hd
    apply dual.injective
    rw [map_zero]
    exact AddMonoidHom.ext fun a => hd a
  obtain ⟨w, hw, _, _⟩ := fiber_frame_image143 (p := 3) analytic A dim P W D f bij
    (dualPair66B2 3 dual) (left94J2 P W dual l e) right e
  have inv (σ : Gal L) (x : FourPairs (Fin (2*g)) → ℤ_[3]) :
      w.symm ((zarhinAction analytic 3 A dim (residueRestriction K L σ)).val *ᵥ x) =
        primaryGaloisRep W.variety 3 σ (w.symm x) := by
    apply w.injective
    rw [w.apply_symm_apply, hw, w.apply_symm_apply]
  refine ⟨w, hw, inv, ?_⟩
  intro σ
  rw [geo7_kernel, metric_marking_fixed W.variety 3 e σ]
  constructor
  · intro h x
    rw [inv]
    apply Subtype.ext
    let y := torsionPoint46 (p := 3) W.variety 1 (w.symm x)
    obtain ⟨z, hz⟩ := e.surjective ⟨y.val, by simpa using y.property⟩
    have he : (e z).val = y.val := congrArg Subtype.val hz
    change σ • y.val = y.val
    rw [← he]
    exact h z
  · intro h z
    have sur : Function.Surjective (torsionPoint46 (p := 3) W.variety 1) := by
      intro y
      obtain ⟨q, rfl⟩ := (geometricQuot473 W.variety 3 1 analytic).surjective y
      refine Quotient.inductionOn q ?_
      intro t
      exact ⟨t, rfl⟩
    obtain ⟨y, hy⟩ := sur ⟨(e z).val, by simpa using (e z).property⟩
    have he : (y.val 1).val = (e z).val :=
      congrArg (fun a : division W.variety.Points (3^1) => a.val) hy
    have hx := h (w y)
    rw [inv, w.symm_apply_apply] at hx
    rw [← he]
    exact congrArg (fun a : division W.variety.Points (3^1) => a.val) hx
end Q473Plus.Effect.RankTables
