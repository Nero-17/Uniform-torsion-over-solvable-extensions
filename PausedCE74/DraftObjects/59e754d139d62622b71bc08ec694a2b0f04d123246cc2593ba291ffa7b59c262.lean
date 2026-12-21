import Q473StrataOpenInverse
import Q473StrataOpenLocalization
import Q473StrataInnerGood
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload MvPolynomial AlgebraicGeometry CategoryTheory Strat22
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
variable {K B T : Type} [Field K]

theorem chartOpenImmersion24 (E : List (MvPolynomial (B ⊕ T) K)) (q g : MvPolynomial (B ⊕ T) K) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (chartOpenMap24 E q g).toRingHom)) := by
  let R := MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g
  let C := MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E (q*g)
  let Q : R := Ideal.Quotient.mk (chartIdeal E g) (rename some q)
  let L := Localization.Away Q
  letI : Algebra R C := (chartOpenMap24 E q g).toRingHom.toAlgebra
  letI : IsScalarTower K R C := IsScalarTower.of_algebraMap_eq fun x =>
    ((chartOpenMap24 E q g).commutes x).symm
  have hq : IsUnit (algebraMap R C Q) := chartOpenUnit24 E q g
  have hL : IsUnit (algebraMap R L Q) :=
    IsLocalization.map_units L (⟨Q,Submonoid.mem_powers Q⟩ : Submonoid.powers Q)
  obtain ⟨w,hw⟩ := hL
  have hu : algebraMap R L Q * (↑(w⁻¹) : L) = 1 := by rw [← hw,Units.mul_inv]
  obtain ⟨h,hr,hn⟩ := chartOpenInverseAux24 E q g (IsScalarTower.toAlgHom K R L) _ hu
  have overR : Nonempty (C →ₐ[R] L) := by
    refine chartOpenOverParent24 (chartIdeal E g) h _ Q hu ?_ ?_
    · intro i
      change h (chartOpenMap24 E q g (Ideal.Quotient.mk (chartIdeal E g) (X (some i)))) = _
      rw [chartOpenMap_some24]
      simpa only [rename_X] using hr (X i)
    · change h (chartOpenMap24 E q g (Ideal.Quotient.mk (chartIdeal E g) (X none))) = _
      rw [chartOpenMap_none24,map_mul,hn,hr]
      rfl
  obtain ⟨v⟩ := overR
  have rigid : ∀ f : C →ₐ[R] C, f = AlgHom.id R C := by
    refine chartOpenRigid24 (chartIdeal E (q*g))
      (fun i => Ideal.Quotient.mk (chartIdeal E g) (X (some i)))
      (Ideal.Quotient.mk (chartIdeal E g) (X none)) Q
      (chartOpenMap_some24 E q g) ?_ hq
    change chartOpenMap24 E q g (Ideal.Quotient.mk (chartIdeal E g) (X none)) =
      _ * chartOpenMap24 E q g (Ideal.Quotient.mk (chartIdeal E g) (rename some q))
    rw [chartOpenMap_none24,chartOpenMap_rename24]
  letI : IsLocalization.Away Q C := chartOpenLocalization24 Q hq v rigid
  exact IsOpenImmersion.of_isLocalization (S := C) Q

theorem chartActualInnerGood24 (E : List (MvPolynomial (B ⊕ T) K)) (b q g : MvPolynomial (B ⊕ T) K)
    (p : Good (chartFamily E g)) : Good (chartFamily (b :: E) (q*g)) := by
  letI := chartOpenImmersion24 E q g
  exact chartInnerGood24 E b q g p _ (chartOpenMapSquare24 E q g)

#print axioms chartActualInnerGood24
end Q473Plus.Effect.FiniteProof.Strat23Support
