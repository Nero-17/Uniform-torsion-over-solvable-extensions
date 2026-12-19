import Q473.CountBridge.Controlled
import Q473.CountBridge.FiniteTypeModels

open AlgebraicGeometry CategoryTheory

namespace Q473.CountBridge

universe u

variable {k : Type u} [Field k] {Y : Scheme.{u}}

/-- For finite étale covers of finite type affine bases, ask for a representing
scheme of finite type over the base and the prescribed property of its fibres. -/
def HasControlledWeilModels (y : Y ⟶ ptSpec k) (D : ℕ)
    (good : VarietyProperty.{u}) : Prop :=
  ∀ e : ℕ, 0 < e → e ≤ D →
    ∀ (R A : Type u) [CommRing R] [CommRing A] [Algebra k R] [Algebra R A]
      [Algebra.FiniteType k R] [IsDomain R] [Module.Finite R A] [Module.Free R A],
      Module.finrank R A = e → IsFinite (Spec.algebraMap R A) →
      Etale (Spec.algebraMap R A) →
      ∃ (W : Scheme.{u}) (w : W ⟶ Spec (CommRingCat.of R)),
        Nonempty (WeilRepresentation (Spec.algebraMap R A) (Spec.algebraMap k R) y w) ∧
        LocallyOfFiniteType w ∧ QuasiCompact w ∧
        (onParameters w (Spec.algebraMap k R) Set.univ).goodFibers good

theorem HasControlledWeilModels.finiteType {y : Y ⟶ ptSpec k} {D : ℕ}
    {good : VarietyProperty.{u}} (H : HasControlledWeilModels y D good) :
    HasFiniteTypeEtaleWeilModels y D (Controlled good) := by
  intro e he hd R A _ _ _ _ _ _ _ _ hr hf het
  obtain ⟨W, w, hrep, hw, hq, hg⟩ := H e he hd R A hr hf het
  have hbase : LocallyOfFiniteType (Spec.algebraMap k R) := by
    unfold Spec.algebraMap
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    change RingHom.FiniteType (algebraMap k R)
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hqc : QuasiCompact (Spec.algebraMap k R) := by
    unfold Spec.algebraMap
    infer_instance
  exact ⟨W, w, hrep, controlled_base w (Spec.algebraMap k R) hg isClosed_univ,
    inferInstance, inferInstance⟩

theorem HasControlledWeilModels.eligible [CharZero k] {y : Y ⟶ ptSpec k} {D : ℕ}
    {good : VarietyProperty.{u}} (H : HasControlledWeilModels y D good) :
    HasEligibleWeilModels y D (Controlled good) :=
  H.finiteType.eligible

end Q473.CountBridge
