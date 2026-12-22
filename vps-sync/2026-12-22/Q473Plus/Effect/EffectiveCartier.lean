import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.LinearAlgebra.Span.Basic

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable {R : Type} [CommRing R] [IsDomain R]

theorem principal_cartier (J : Ideal R) (hj : J ≠ ⊥) (t : R) (ht : J = Ideal.span {t}) :
    IsRegular t ∧ ∃ e : R ≃ₗ[R] J, ∀ a, (e a : R) = a * t := by
  subst J
  have h : t ≠ 0 := by
    rintro rfl
    exact hj (by simp)
  exact ⟨isRegular_iff_ne_zero.mpr h, LinearEquiv.toSpanNonzeroSingleton R R t h, fun _ => rfl⟩

variable {X : Scheme.{0}} [IsIntegral X] (I : X.IdealSheafData)

set_option backward.isDefEq.respectTransparency false in
theorem ideal_nonzero_chart (hi : I ≠ ⊥) (U : X.affineOpens) [Nonempty U.1] :
    I.ideal U ≠ ⊥ := by
  intro hu
  apply hi
  apply Scheme.IdealSheafData.ext
  funext V
  change I.ideal V = ⊥
  by_cases hv : Nonempty V.1
  · have mem (W : X.Opens) [Nonempty W] : genericPoint X ∈ W :=
      ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr (by simpa using ‹Nonempty W›)
    obtain ⟨a,b,e,ha⟩ := exists_basicOpen_le_affine_inter U.2 V.2
      (genericPoint X) ⟨mem U.1,mem V.1⟩
    let W := X.affineBasicOpen (U := U) a
    have hw : Nonempty W.1 := ⟨⟨genericPoint X,ha⟩⟩
    have hwu : W ≤ U := X.affineBasicOpen_le a
    have hwv : W ≤ V := by
      change X.basicOpen a ≤ V.1
      rw [e]
      exact X.basicOpen_le b
    have hz : I.ideal W = ⊥ := by rw [← I.map_ideal hwu, hu, Ideal.map_bot]
    rw [← I.map_ideal hwv] at hz
    exact (Ideal.map_eq_bot_iff_of_injective
      (f := (X.presheaf.map (homOfLE (show W.1 ≤ V.1 from hwv)).op).hom)
      (map_injective_of_isIntegral X _)).mp hz
  · have e : V.1 = ⊥ := by
      ext x
      exact iff_of_false (fun hx => hv ⟨⟨x,hx⟩⟩) id
    have : Subsingleton Γ(X,V.1) := by rw [e]; infer_instance
    exact Subsingleton.elim _ _

theorem cartier_chart (hi : I ≠ ⊥) (U : X.affineOpens) [Nonempty U.1]
    (t : Γ(X,U.1)) (ht : I.ideal U = Ideal.span {t}) :
    IsRegular t ∧ ∃ e : Γ(X,U.1) ≃ₗ[Γ(X,U.1)] I.ideal U, ∀ a, (e a : Γ(X,U.1)) = a * t :=
  principal_cartier _ (ideal_nonzero_chart I hi U) t ht

theorem cartier_stalk (hi : I ≠ ⊥) (U : X.affineOpens) (x : X) (hx : x ∈ U.1)
    (t : X.presheaf.stalk x)
    (ht : (I.ideal U).map (X.presheaf.germ U.1 x hx).hom = Ideal.span {t}) :
    IsRegular t ∧ ∃ e : X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      (I.ideal U).map (X.presheaf.germ U.1 x hx).hom,
      ∀ a, (e a : X.presheaf.stalk x) = a * t := by
  have : Nonempty U.1 := ⟨⟨x,hx⟩⟩
  apply principal_cartier _ _ t ht
  exact (Ideal.map_eq_bot_iff_of_injective
    (f := (X.presheaf.germ U.1 x hx).hom)
    (germ_injective_of_isIntegral X x hx)).not.mpr (ideal_nonzero_chart I hi U)

theorem cartier_overlap (U V W : X.affineOpens) [Nonempty W.1]
    (hu : W ≤ U) (hv : W ≤ V) (s : Γ(X,U.1)) (t : Γ(X,V.1))
    (hs : I.ideal U = Ideal.span {s}) (ht : I.ideal V = Ideal.span {t}) :
    Associated (X.presheaf.map (homOfLE (show W.1 ≤ U.1 from hu)).op s)
      (X.presheaf.map (homOfLE (show W.1 ≤ V.1 from hv)).op t) := by
  have e := (I.map_ideal hu).trans (I.map_ideal hv).symm
  rw [hs,ht,Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_singleton] at e
  exact Ideal.span_singleton_eq_span_singleton.mp e
end Q473Plus.Effect.Payload
