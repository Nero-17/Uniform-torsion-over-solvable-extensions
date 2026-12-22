import Q473Plus.Effect.CommonEquation
namespace Q473Plus.Effect.RelativeConstants
open scoped TensorProduct
set_option maxHeartbeats 550000

theorem normalized_chart (k S Ω : Type) [Field k] [CharZero k] [CommRing S] [IsDomain S]
    [Algebra k S] [Algebra.FiniteType k S] [Field Ω] [Algebra k Ω] [IsDomain (S ⊗[k] Ω)] :
    ∃ (n : ℕ) (f : MvPolynomial (Fin n) k →ₐ[k] S),
    let P := MvPolynomial (Fin n) k
    letI : Algebra P S := f.toRingHom.toAlgebra
    ∃ _ : IsScalarTower k P S, Function.Injective f ∧ Module.Finite P S ∧
    ∃ (s : S) (a : P) (F : MvPolynomial (Option (Fin n)) k),
      f a ≠ 0 ∧ F = (MvPolynomial.optionEquivLeft k (Fin n)).symm (minpoly P s) ∧
      Irreducible (MvPolynomial.map (algebraMap k Ω) F) ∧
      Nonempty ((MvPolynomial (Option (Fin n)) k ⧸ Ideal.span {F}) ≃ₐ[k]
        Algebra.adjoin P {s}) ∧
      Nonempty (Localization.Away (algebraMap P (Algebra.adjoin P {s}) a) ≃ₐ[P]
        Localization.Away (algebraMap P S a)) := by
  obtain ⟨n,f,inj,fin⟩ := exists_finite_inj_algHom_of_fg k S
  let P := MvPolynomial (Fin n) k
  letI : Algebra P S := f.toRingHom.toAlgebra
  have st : IsScalarTower k P S := IsScalarTower.of_algebraMap_eq (fun x => (f.commutes x).symm)
  have : FaithfulSMul P S := (faithfulSMul_iff_algebraMap_injective P S).mpr inj
  have : Module.Finite P S := fin
  have : Module.IsTorsionFree P S := by infer_instance
  letI := FractionRing.liftAlgebra P (FractionRing S)
  letI := FractionRing.isScalarTower_liftAlgebra P (FractionRing S)
  have comm : (algebraMap S (FractionRing S)).comp (algebraMap P S) =
      (algebraMap (FractionRing P) (FractionRing S)).comp (algebraMap P (FractionRing P)) :=
    (IsScalarTower.algebraMap_eq P S (FractionRing S)).symm.trans
      (IsScalarTower.algebraMap_eq P (FractionRing P) (FractionRing S))
  obtain ⟨s,a,F,ha,_,he,hi,e,j⟩ := generic_chart k (Fin n) Ω (S := S) (K := FractionRing P) (L := FractionRing S) comm
  refine ⟨n,f,st,inj,fin,s,a,F,?_,he,hi,e,j⟩
  exact (map_ne_zero_iff f inj).mpr ha
#print axioms normalized_chart
end Q473Plus.Effect.RelativeConstants
