import Q473StrataReviewI
namespace Q473Plus.Effect.FiniteProof.Lift19
open Polynomial IntermediateField
variable (R : Type) [CommRing R] [IsDomain R] {K L : Type}
  [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra K L]

theorem primitiveAwayDegree21 (z : algebraicClosure K L) (gen : K⟮z⟯ = ⊤) :
    ∃ d : R, d ≠ 0 ∧ ∃ (j : Localization.Away d →+* K)
      (P : Polynomial (Localization.Away d)),
      (∀ r, j (algebraMap R (Localization.Away d) r) = algebraMap R K r) ∧
      P.Monic ∧ P.map j = minpoly K z ∧
      (P.map ((algebraMap K L).comp j)).eval z.val = 0 ∧
      P.natDegree = Module.finrank K (algebraicClosure K L) ∧
      ∀ (Ω : Type) [Field Ω] (φ : Localization.Away d →+* Ω),
        (P.map φ).Monic ∧
        (P.map φ).natDegree = Module.finrank K (algebraicClosure K L) ∧
        (P.map φ).roots.card ≤ Module.finrank K (algebraicClosure K L) := by
  obtain ⟨d,hd,chooseP⟩ := primitiveOpenPolynomial21 R z
  have hu : IsUnit (algebraMap R K d) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hd)
  let j : Localization.Away d →+* K :=
    IsLocalization.Away.lift d (g := algebraMap R K) hu
  have comp (r : R) : j (algebraMap R (Localization.Away d) r) = algebraMap R K r :=
    IsLocalization.Away.lift_eq d (g := algebraMap R K) hu r
  letI : Algebra (Localization.Away d) K := j.toAlgebra
  letI : IsScalarTower R (Localization.Away d) K :=
    IsScalarTower.of_algebraMap_eq fun r => (comp r).symm
  obtain ⟨P,hm,eq,deg,special⟩ := chooseP (Localization.Away d)
    (IsLocalization.Away.algebraMap_isUnit d)
  change P.map j = minpoly K z at eq
  have rank : (minpoly K z).natDegree = Module.finrank K (algebraicClosure K L) := by
    have hz := Algebra.IsIntegral.isIntegral (R := K) z
    rw [← IntermediateField.adjoin.finrank hz, gen]
    exact (LinearEquiv.ofBijective
      (⊤ : IntermediateField K (algebraicClosure K L)).val.toLinearMap
      ⟨fun _ _ h => Subtype.ext h, fun x => ⟨⟨x, by simp⟩, rfl⟩⟩).finrank_eq
  refine ⟨d,hd,j,P,comp,hm,eq,?_,deg.trans rank,?_⟩
  · rw [← Polynomial.map_map, eq, Polynomial.eval_map]
    have h := congrArg (algebraicClosure K L).val (minpoly.aeval K z)
    have hh : Polynomial.aeval z.val (minpoly K z) = 0 := by
      exact (Polynomial.aeval_algHom_apply (algebraicClosure K L).val z (minpoly K z)).trans (h.trans (map_zero _))
    simpa only [Polynomial.aeval_def] using hh
  · intro Ω _ φ
    obtain ⟨monic,degree⟩ := special Ω φ
    exact ⟨monic,degree.trans rank,(Polynomial.card_roots' _).trans_eq (degree.trans rank)⟩

#print axioms primitiveAwayDegree21
end Q473Plus.Effect.FiniteProof.Lift19

