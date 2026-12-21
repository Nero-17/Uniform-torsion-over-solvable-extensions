import Q473StrataOpenInverse
import Q473StrataOpenLocalization
import Q473StrataInnerGood
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload MvPolynomial AlgebraicGeometry CategoryTheory Strat22

set_option maxHeartbeats 4200000
variable {K B T : Type} [Field K]

private theorem openFromRingNative10 {R C : Type} [CommRing R] [CommRing C]
    [Algebra R C] (Q : R) (hq : IsUnit (algebraMap R C Q))
    (inverse : ∀ (L : Type) [CommRing L] [Algebra R L], ∀ u : L,
      algebraMap R L Q * u = 1 → Nonempty (C →ₐ[R] L))
    (rigid : ∀ f : C →ₐ[R] C, f = AlgHom.id R C) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R C))) := by
  let L := Localization.Away Q
  have hL : IsUnit (algebraMap R L Q) :=
    IsLocalization.map_units L (⟨Q,Submonoid.mem_powers Q⟩ : Submonoid.powers Q)
  obtain ⟨w,hw⟩ := hL
  have hu : algebraMap R L Q * (↑(w⁻¹) : L) = 1 := by rw [← hw,Units.mul_inv]
  obtain ⟨v⟩ := inverse L _ hu
  letI : IsLocalization.Away Q C := chartOpenLocalization24 Q hq v rigid
  exact IsOpenImmersion.of_isLocalization (S := C) Q

private theorem openTransportNative11 {R C : Type} [CommRing R] [CommRing C]
    [Algebra K R] [Algebra K C] (f : R →ₐ[K] C)
    (make : ∀ [Algebra R C] [IsScalarTower K R C], algebraMap R C = f.toRingHom →
      IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R C)))) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom f.toRingHom)) := by
  letI : Algebra R C := f.toRingHom.toAlgebra
  have hf : algebraMap R C = f.toRingHom := rfl
  letI : IsScalarTower K R C := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  have result := make hf
  rw [hf] at result
  exact result

private theorem compTowerNative14 {R L : Type} [CommRing R] [CommRing L] [Algebra K R] [Algebra R L] [Algebra K L] (h : ∀ x : K, algebraMap K L x = algebraMap R L (algebraMap K R x)) : IsScalarTower K R L := IsScalarTower.of_algebraMap_eq h

private theorem openInverseNative11 (E : List (MvPolynomial (B ⊕ T) K))
    (q g : MvPolynomial (B ⊕ T) K)
    [Algebra (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g) (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E (q*g))] [IsScalarTower K (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g) (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E (q*g))]
    (hf : algebraMap (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g) (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E (q*g)) = (chartOpenMap24 E q g).toRingHom)
    (L : Type) [CommRing L] [Algebra (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g) L] (u : L)
    (hu : algebraMap (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g) L (Ideal.Quotient.mk (chartIdeal E g) (rename some q)) * u = 1) :
    Nonempty ((MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E (q*g)) →ₐ[(MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g)] L) := by
  let R := (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g)
  letI : Algebra K L := ((algebraMap R L).comp (algebraMap K R)).toAlgebra
  letI : IsScalarTower K R L := compTowerNative14 (K := K) (R := R) (L := L) (fun _ => rfl)
  obtain ⟨h,hr,hn⟩ := chartOpenInverseAux24 E q g (IsScalarTower.toAlgHom K R L) u hu
  refine chartOpenOverParent24 (chartIdeal E g) h u (Ideal.Quotient.mk (chartIdeal E g) (rename some q)) hu ?_ ?_
  · intro i
    rw [hf]
    change h (chartOpenMap24 E q g (Ideal.Quotient.mk (chartIdeal E g) (X (some i)))) = _
    rw [chartOpenMap_some24]
    have hx := hr (X i)
    simp only [rename_X] at hx
    exact hx
  · rw [hf]
    change h (chartOpenMap24 E q g (Ideal.Quotient.mk (chartIdeal E g) (X none))) = _
    rw [chartOpenMap_none24,map_mul,hn,hr]
    rfl

private theorem openRigidNative11 (E : List (MvPolynomial (B ⊕ T) K))
    (q g : MvPolynomial (B ⊕ T) K)
    [Algebra (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g) (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E (q*g))] [IsScalarTower K (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g) (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E (q*g))]
    (hf : algebraMap (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g) (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E (q*g)) = (chartOpenMap24 E q g).toRingHom) :
    ∀ f : (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E (q*g)) →ₐ[(MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g)] (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E (q*g)), f = AlgHom.id (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g) (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E (q*g)) := by
  refine chartOpenRigid24 (chartIdeal E (q*g))
    (fun i => Ideal.Quotient.mk (chartIdeal E g) (X (some i)))
    (Ideal.Quotient.mk (chartIdeal E g) (X none)) (Ideal.Quotient.mk (chartIdeal E g) (rename some q)) ?_ ?_ ?_
  · intro i
    rw [hf]
    exact chartOpenMap_some24 E q g i
  · rw [hf]
    change chartOpenMap24 E q g (Ideal.Quotient.mk (chartIdeal E g) (X none)) =
      _ * chartOpenMap24 E q g (Ideal.Quotient.mk (chartIdeal E g) (rename some q))
    rw [chartOpenMap_none24,chartOpenMap_rename24]
  · rw [hf]
    exact chartOpenUnit24 E q g

theorem chartOpenImmersion24 (E : List (MvPolynomial (B ⊕ T) K)) (q g : MvPolynomial (B ⊕ T) K) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (chartOpenMap24 E q g).toRingHom)) := by
  refine openTransportNative11 (chartOpenMap24 E q g) ?_
  intro alg tower hf
  refine openFromRingNative10 (C := (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E (q*g))) (Ideal.Quotient.mk (chartIdeal E g) (rename some q)) ?_
    (openInverseNative11 E q g hf) (openRigidNative11 E q g hf)
  rw [hf]
  exact chartOpenUnit24 E q g

theorem chartActualInnerGood24 (E : List (MvPolynomial (B ⊕ T) K)) (b q g : MvPolynomial (B ⊕ T) K)
    (p : Good (chartFamily E g)) : Good (chartFamily (b :: E) (q*g)) := by

  exact @chartInnerGood24 K B T _ E b q g p _ (chartOpenImmersion24 E q g) (chartOpenMapSquare24 E q g)

#print axioms chartActualInnerGood24
end Q473Plus.Effect.FiniteProof.Strat23Support





