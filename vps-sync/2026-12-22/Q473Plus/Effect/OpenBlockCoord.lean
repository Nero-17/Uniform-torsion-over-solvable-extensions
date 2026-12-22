import Q473Plus.Effect.AffineTransitions
import Q473Plus.Effect.OverlapCoordinate
namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Payload KaehlerDifferential
open scoped nonZeroDivisors
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
theorem open_block_coord {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of k)) {U V : X.Opens} [Nonempty U] [Nonempty V]
    (au : IsAffineOpen U) (av : IsAffineOpen V) (h : V ≤ U) {r s : ℕ} :
    letI := baseField π
    letI := (baseRing π U).toAlgebra
    letI := (baseRing π V).toAlgebra
    letI : IsScalarTower k Γ(X,U) X.functionField := affine_base_tower π
    letI : IsScalarTower k Γ(X,V) X.functionField := affine_base_tower π
    letI := functionField_isFractionRing_of_isAffineOpen X U au
    letI := functionField_isFractionRing_of_isAffineOpen X V av
    ∀ (b : Module.Basis (Fin r) Γ(X,U) (KaehlerDifferential k Γ(X,U)))
      (c : Module.Basis (Fin s) Γ(X,V) (KaehlerDifferential k Γ(X,V)))
      (j : Fin s) (l : Fin r),
      (overlapBasis X.functionField (nonZeroDivisors Γ(X,V)) c).coord j
        (overlapBasis X.functionField (nonZeroDivisors Γ(X,U)) b l) ∈ (imageRing π V).toSubring := by
  let := baseField π
  let := (baseRing π U).toAlgebra
  let := (baseRing π V).toAlgebra
  let : IsScalarTower k Γ(X,U) X.functionField := affine_base_tower π
  let : IsScalarTower k Γ(X,V) X.functionField := affine_base_tower π
  let := functionField_isFractionRing_of_isAffineOpen X U au
  let := functionField_isFractionRing_of_isAffineOpen X V av
  intro b c j l
  obtain ⟨alg,tower,compat,_⟩ := affine_etale_restriction π au av h
  have ht (a : Γ(X,U)) : algebraMap Γ(X,U) X.functionField a ∈ (imageRing π V).toSubring :=
    ⟨algebraMap Γ(X,U) Γ(X,V) a,(IsScalarTower.algebraMap_apply Γ(X,U) Γ(X,V) X.functionField a).symm⟩
  rw [show overlapBasis X.functionField (nonZeroDivisors Γ(X,U)) b l = KaehlerDifferential.map k k Γ(X,U) X.functionField (b l) by rw [overlapBasis,Module.Basis.ofIsLocalizedModule_apply]]
  have hm : b l ∈ Submodule.span Γ(X,U) (Set.range (D k Γ(X,U))) := by
    rw [span_range_derivation]; trivial
  generalize b l = w at hm ⊢
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    rw [map_D,IsScalarTower.algebraMap_apply Γ(X,U) Γ(X,V) X.functionField]
    exact overlapCoordinate X.functionField c j _
  | zero => rw [map_zero,map_zero]; exact Subring.zero_mem _
  | add x y _ _ hx hy => rw [map_add,map_add]; exact Subring.add_mem _ hx hy
  | smul a x _ hx =>
    rw [map_smul, ← IsScalarTower.algebraMap_smul X.functionField a, map_smul,smul_eq_mul]
    exact Subring.mul_mem _ (ht a) hx
#print axioms open_block_coord
end Q473Plus.Effect.Degree
