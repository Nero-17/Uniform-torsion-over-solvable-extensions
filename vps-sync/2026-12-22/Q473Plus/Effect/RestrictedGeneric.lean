import Q473Plus.Effect.AffineTransitions
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Module KaehlerDifferential
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K]
  (π : X ⟶ Spec (CommRingCat.of K)) {V W : X.Opens} [Nonempty V] [Nonempty W]
  (av : IsAffineOpen V) (aw : IsAffineOpen W) (g : W ≤ V) {n : ℕ}
include av aw in
theorem restricted_generic_basis :
    letI := baseField π
    letI := (baseRing π V).toAlgebra
    letI := (baseRing π W).toAlgebra
    letI := affine_base_tower π (V := V)
    letI := affine_base_tower π (V := W)
    letI := functionField_isFractionRing_of_isAffineOpen X _ av
    letI := functionField_isFractionRing_of_isAffineOpen X _ aw
    ∀ (b : Basis (Fin n) Γ(X,V) (KaehlerDifferential K Γ(X,V)))
      (x : Fin n → Γ(X,V)), (∀ k, b k = D K Γ(X,V) (x k)) →
    ∀ c : Basis (Fin n) Γ(X,W) (KaehlerDifferential K Γ(X,W)),
      (∀ k, c k = D K Γ(X,W) (X.presheaf.map (homOfLE g).op (x k))) →
      overlapBasis X.functionField (nonZeroDivisors Γ(X,W)) c =
      overlapBasis X.functionField (nonZeroDivisors Γ(X,V)) b := by
  let _ := baseField π
  let _ := (baseRing π V).toAlgebra
  let _ := (baseRing π W).toAlgebra
  have := affine_base_tower π (V := V)
  have := affine_base_tower π (V := W)
  have := functionField_isFractionRing_of_isAffineOpen X _ av
  have := functionField_isFractionRing_of_isAffineOpen X _ aw
  intro b x h c hc
  ext k
  rw [overlapBasis_D X.functionField (nonZeroDivisors Γ(X,W)) c
    (fun l => X.presheaf.map (homOfLE g).op (x l)) hc,
    overlapBasis_D X.functionField (nonZeroDivisors Γ(X,V)) b x h]
  apply congrArg (D K X.functionField)
  exact ConcreteCategory.congr_hom (X.presheaf.germ_res (homOfLE g) (genericPoint X)
    (((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr
      (by simpa using (show Nonempty W from inferInstance)))) (x k)
end
end Q473Plus.Effect.Payload
