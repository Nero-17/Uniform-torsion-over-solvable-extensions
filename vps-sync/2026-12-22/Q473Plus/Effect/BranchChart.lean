import Q473Plus.Effect.BranchFiber
import Q473Plus.Effect.RelativeOpen
import Q473Plus.Effect.DescendNonzero
import Q473Plus.Effect.RootInjection
import Q473Plus.Effect.BranchFraction
import Q473Plus.Effect.TensorFraction
namespace Q473Plus.Effect.RelativeConstants
open IntermediateField AlgebraicGeometry
open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
set_option maxHeartbeats 3200000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero K] [Algebra.EssFiniteType K L]
variable {R S : Type} [CommRing R] [IsDomain R] [CommRing S]
  [Algebra R K] [IsFractionRing R K]
set_option synthInstance.maxHeartbeats 500000
theorem branch_chart [IsDomain S] [IsNoetherianRing R]
    (z : algebraicClosure K L) (gen : K⟮z⟯ = ⊤)
    (q : Polynomial R) (m : q.Monic) (hq : q.map (algebraMap R K) = minpoly K z)
    (i : R →+* S) (j : S →+* L) (inj : Function.Injective j)
    (sq : j.comp i = (algebraMap K L).comp (algebraMap R K))
    (w : S) (hw : j w = z.val) (h : q.eval₂ i w = 0)
    (ft : letI := (AdjoinRoot.lift i w h).toAlgebra
          Algebra.FiniteType (AdjoinRoot q) S) :
    letI := (AdjoinRoot.lift i w h).toAlgebra
    ∃ (l : AdjoinRoot q →+* algebraicClosure K L),
      l (AdjoinRoot.root q) = z ∧
      (letI := l.toAlgebra
       IsFractionRing (AdjoinRoot q) (algebraicClosure K L) ∧
       ∃ (s : S) (b : R) (n : ℕ), s ≠ 0 ∧ b ≠ 0 ∧
        Algebra.IsStandardSmoothOfRelativeDimension n (AdjoinRoot q) (Localization.Away s) ∧
        ∀ (E : Type) [Field E] [Algebra (AdjoinRoot q) E],
          algebraMap (AdjoinRoot q) E (algebraMap R (AdjoinRoot q) b) ≠ 0 →
          GeometricallyIntegral (Spec.map (CommRingCat.ofHom
            (algebraMap E (E ⊗[AdjoinRoot q] Localization.Away s)))) ∧
          topologicalKrullDim ↥((PrimeSpectrum.basicOpen ((1 : E) ⊗ₜ[AdjoinRoot q] s) :
            Set (PrimeSpectrum (E ⊗[AdjoinRoot q] S)))ᶜ) <
            ringKrullDim (S ⊗[AdjoinRoot q] (algebraicClosure K L))) := by
  letI := (AdjoinRoot.lift i w h).toAlgebra
  letI := ((algebraMap K (algebraicClosure K L)).comp (algebraMap R K)).toAlgebra
  letI : IsScalarTower R K (algebraicClosure K L) := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨φ,hφ,hz⟩ := adjoinRoot_embedding q m z hq
  have : IsDomain (AdjoinRoot q) := Function.Injective.isDomain φ hφ
  letI := φ.toRingHom.toAlgebra
  letI := ((algebraMap (algebraicClosure K L) L).comp φ.toRingHom).toAlgebra
  letI : IsScalarTower (AdjoinRoot q) (algebraicClosure K L) L := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsFractionRing (AdjoinRoot q) (algebraicClosure K L) := adjoinRoot_fraction q z φ hφ hz gen
  have e : j.comp (AdjoinRoot.lift i w h) = (algebraMap (algebraicClosure K L) L).comp φ.toRingHom := by
    ext x
    · change j (AdjoinRoot.lift i w h (algebraMap R (AdjoinRoot q) x)) =
        algebraMap (algebraicClosure K L) L (φ (algebraMap R (AdjoinRoot q) x))
      rw [φ.commutes, show AdjoinRoot.lift i w h (algebraMap R (AdjoinRoot q) x) = i x from
        DFunLike.congr_fun (AdjoinRoot.lift_comp_of h) x]
      exact DFunLike.congr_fun sq x
    · change j (AdjoinRoot.lift i w h (AdjoinRoot.root q)) = algebraMap (algebraicClosure K L) L (φ (AdjoinRoot.root q))
      rw [AdjoinRoot.lift_root,hz]
      exact hw
  let f : S →ₐ[AdjoinRoot q] L := { j with commutes' := fun x => DFunLike.congr_fun e x }
  have : Module.Finite R (AdjoinRoot q) := m.finite_adjoinRoot
  have : IsNoetherianRing (AdjoinRoot q) := inferInstance
  have : Algebra.FiniteType (AdjoinRoot q) S := ft
  obtain ⟨s,a,n,hs,ha,sm,gi⟩ := relative_open K L f inj
  obtain ⟨b,hb,hd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) a).exists_ne_zero_dvd
    (mem_nonZeroDivisors_of_ne_zero ha)
  refine ⟨φ.toRingHom,hz,adjoinRoot_fraction q z φ hφ hz gen,s,b,n,hs,hb,sm,?_⟩
  intro E _ _ he
  exact gi E (fun h => he (zero_dvd_iff.mp (h ▸ map_dvd (algebraMap (AdjoinRoot q) E) hd)))
#print axioms branch_chart
end Q473Plus.Effect.RelativeConstants
