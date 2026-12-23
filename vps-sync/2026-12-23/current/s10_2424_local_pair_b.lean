import Mathlib

namespace Q473.CE74.LocalPairB

variable {L : Type*} [Field L] (B : Subring L) [IsFractionRing B L] [IsIntegrallyClosed B]

/-- Inside the fixed field the invariant coordinates are its intersection with B. -/
theorem normal_intersection (K : Subfield L) :
    IsIntegrallyClosed (B.comap K.subtype) := by
  let S := B.comap K.subtype
  let i : S →+* B := (K.subtype.comp S.subtype).codRestrict B (fun x => x.property)
  letI : Algebra S B := i.toAlgebra
  letI : Algebra S L := (K.subtype.comp S.subtype).toAlgebra
  letI : IsScalarTower S B L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j : K →ₐ[S] L := { K.subtype with commutes' := fun _ => rfl }
  haveI : IsIntegrallyClosedIn S K := by
    apply Subring.isIntegrallyClosedIn_iff.mpr
    intro x hx
    have h : IsIntegral B (j x) := (hx.map j).tower_top
    exact Subring.isIntegrallyClosed_iff.mp (inferInstance : IsIntegrallyClosed B) h
  exact IsIntegrallyClosed.of_isIntegrallyClosedIn S K

theorem invariant_normal (G : Type*) [Group G] [MulSemiringAction G L] :
    IsIntegrallyClosed (B.comap (FixedPoints.subfield G L).subtype) :=
  normal_intersection B _

theorem invariant_normalization (G : Type*) [Group G] [MulSemiringAction G L]
    (A : Type*) [CommRing A] [Algebra A B] [Algebra A L] [IsScalarTower A B L]
    [Algebra.IsIntegral A B] [Algebra A (FixedPoints.subfield G L)]
    [IsScalarTower A (FixedPoints.subfield G L) L] :
    B.comap (FixedPoints.subfield G L).subtype =
      (integralClosure A (FixedPoints.subfield G L)).toSubring := by
  let j := IsScalarTower.toAlgHom A (FixedPoints.subfield G L) L
  ext x
  change j x ∈ B ↔ IsIntegral A x
  rw [← isIntegral_algHom_iff j j.injective]
  constructor
  · intro hx
    exact (IsIntegralClosure.isIntegral_iff (A := B) (R := A) (B := L)).mpr ⟨⟨j x, hx⟩, rfl⟩
  · intro hx
    obtain ⟨b, hb⟩ := (IsIntegralClosure.isIntegral_iff (A := B) (R := A) (B := L)).mp hx
    rw [← hb]
    exact b.property

end Q473.CE74.LocalPairB
