import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section
namespace Q473.S11BaseChange
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X Y : Scheme.{u}}

abbrev incl (k K : Type u) [Field k] [Field K] [Algebra k K] :=
  CommRingCat.ofHom (algebraMap k K)

abbrev scalar {F : Type u} [Field F] (f : X ⟶ Spec (.of F)) (U : X.Opens) :=
  (Scheme.ΓSpecIso (.of F)).inv ≫ f.appLE ⊤ U (by simp)

theorem square (f : X ⟶ Spec (.of k)) (p : Y ⟶ X) (q : Y ⟶ Spec (.of K))
    (H : IsPullback p q f (Spec.map (incl k K))) (U : X.Opens) (hU : IsAffineOpen U) :
    IsAffineOpen (p ⁻¹ᵁ U) ∧
    IsPushout (scalar f U) (incl k K) (p.app U) (scalar q (p ⁻¹ᵁ U)) := by
  have hS := isAffineOpen_top (Spec (CommRingCat.of k))
  have hT := isAffineOpen_top (Spec (CommRingCat.of K))
  have ht : ⊤ ≤ (Spec.map (incl k K)) ⁻¹ᵁ ⊤ := by simp
  have hx : U ≤ f ⁻¹ᵁ ⊤ := by simp
  have hy : p ⁻¹ᵁ U = p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ ⊤ := by simp
  constructor
  · have : IsAffine _ := hU
    have : IsAffine _ := hS
    have : IsAffine _ := hT
    exact .of_isIso (Scheme.Hom.isPullback_resLE H ht hx hy).isoPullback.hom
  · have h := (isIso_pushoutSection_iff H ht hx hy).mp
      (isIso_pushoutSection_of_isAffineOpen H ht hx hy hS hT hU)
    refine h.of_iso (Scheme.ΓSpecIso (.of k)) (Iso.refl _)
      (Scheme.ΓSpecIso (.of K)) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp [scalar]
    · have e : (Spec.map (incl k K)).appLE ⊤ ⊤ ht = (Spec.map (incl k K)).appTop :=
        Scheme.Hom.appLE_eq_app (Spec.map (incl k K)) (U := ⊤)
      rw [e]
      exact Scheme.ΓSpecIso_naturality (incl k K)
    · simp [Scheme.Hom.appLE_eq_app]
    · simp [scalar]

set_option backward.isDefEq.respectTransparency false in
theorem algebra_square (f : X ⟶ Spec (.of k)) (p : Y ⟶ X) (q : Y ⟶ Spec (.of K))
    (H : IsPullback p q f (Spec.map (incl k K))) (U : X.Opens) (hU : IsAffineOpen U) :
    letI := (scalar f U).hom.toAlgebra
    letI := (p.app U).hom.toAlgebra
    letI := (scalar q (p ⁻¹ᵁ U)).hom.toAlgebra
    letI := (scalar f U ≫ p.app U).hom.toAlgebra
    letI : IsScalarTower k Γ(X, U) Γ(Y, p ⁻¹ᵁ U) := IsScalarTower.of_algebraMap_eq' rfl
    letI : IsScalarTower k K Γ(Y, p ⁻¹ᵁ U) :=
      IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (square f p q H U hU).2.w)
    Algebra.IsPushout k Γ(X, U) K Γ(Y, p ⁻¹ᵁ U) := by
  letI := (scalar f U).hom.toAlgebra
  letI := (p.app U).hom.toAlgebra
  letI := (scalar q (p ⁻¹ᵁ U)).hom.toAlgebra
  letI := (scalar f U ≫ p.app U).hom.toAlgebra
  have h := (square f p q H U hU).2
  letI : IsScalarTower k Γ(X, U) Γ(Y, p ⁻¹ᵁ U) :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower k K Γ(Y, p ⁻¹ᵁ U) :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h.w)
  exact CommRingCat.isPushout_iff_isPushout.mp h

end Q473.S11BaseChange
