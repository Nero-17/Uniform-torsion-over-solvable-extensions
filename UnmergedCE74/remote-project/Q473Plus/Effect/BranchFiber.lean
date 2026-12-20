import Q473Plus.Effect.PrimitiveSquare
import Q473Plus.Effect.RootInjection
import Q473Plus.Effect.BranchFraction
import Q473Plus.Effect.TensorFraction
namespace Q473Plus.Effect.RelativeConstants
open IntermediateField AlgebraicGeometry
open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
set_option maxHeartbeats 1200000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero K] [Algebra.EssFiniteType K L]
variable {R S : Type} [CommRing R] [IsDomain R] [CommRing S]
  [Algebra R K] [IsFractionRing R K]
theorem branch_fiber (z : algebraicClosure K L) (gen : K⟮z⟯ = ⊤)
    (q : Polynomial R) (m : q.Monic) (hq : q.map (algebraMap R K) = minpoly K z)
    (i : R →+* S) (j : S →+* L) (inj : Function.Injective j)
    (sq : j.comp i = (algebraMap K L).comp (algebraMap R K))
    (w : S) (hw : j w = z.val) (h : q.eval₂ i w = 0) :
    letI := (AdjoinRoot.lift i w h).toAlgebra
    ∃ a : AdjoinRoot q →+* algebraicClosure K L,
      a (AdjoinRoot.root q) = z ∧
      (letI := a.toAlgebra
       IsFractionRing (AdjoinRoot q) (algebraicClosure K L) ∧
       GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap (algebraicClosure K L)
         (S ⊗[AdjoinRoot q] (algebraicClosure K L)))))) := by
  letI := (AdjoinRoot.lift i w h).toAlgebra
  letI := ((algebraMap K (algebraicClosure K L)).comp (algebraMap R K)).toAlgebra
  letI : IsScalarTower R K (algebraicClosure K L) := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨φ,hφ,hz⟩ := adjoinRoot_embedding q m z hq
  refine ⟨φ.toRingHom,hz,adjoinRoot_fraction q z φ hφ hz gen,?_⟩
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
  obtain ⟨g,hg,_⟩ := Q473Plus.Dominance.tensor_fraction_injective (C := algebraicClosure K L) f inj
  obtain ⟨_,_,_,_,geo⟩ := primitive_geometry K L
  exact geo _ g hg
#print axioms branch_fiber
end Q473Plus.Effect.RelativeConstants
