import Q473Plus.Effect.SeedQuotient
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Polynomial IntermediateField
set_option maxHeartbeats 1800000
variable (F K : Type) [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
theorem seedRational_sound (p : K[X]) (P : F[X]) (hp : 0 < p.natDegree)
    (hP : Irreducible P) (mon : P.Monic) (div : p ∣ P.map (algebraMap F K))
    (deg : P.natDegree = Module.finrank F K * p.natDegree) : Irreducible p := by
  have np := Polynomial.ne_zero_of_natDegree_gt hp
  obtain ⟨q,hq,dq⟩ := WfDvdMonoid.exists_irreducible_factor
    (Polynomial.not_isUnit_of_natDegree_pos p hp) np
  have : Fact (Irreducible q) := ⟨hq⟩
  have : FiniteDimensional K (AdjoinRoot q) := (AdjoinRoot.powerBasis hq.ne_zero).finite
  have : FiniteDimensional F (AdjoinRoot q) := Module.Finite.trans K (AdjoinRoot q)
  have root : aeval (AdjoinRoot.root q) P = 0 := by
    rw [← Polynomial.aeval_map_algebraMap K]
    apply Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (dq.trans div)
    rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
  have bound : P.natDegree ≤ Module.finrank F (AdjoinRoot q) := by
    rw [minpoly.eq_of_irreducible_of_monic hP root mon]
    exact minpoly.natDegree_le _
  rw [deg,← Module.finrank_mul_finrank F K (AdjoinRoot q),(AdjoinRoot.powerBasis hq.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim] at bound
  have le := Nat.le_of_mul_le_mul_left bound (Module.finrank_pos (R := F) (M := K))
  exact (Polynomial.associated_of_dvd_of_natDegree_le dq np le).irreducible hq

theorem seedRational_hit [CharZero F] (L : Type) [Field L] [Algebra K L] [Algebra F L]
    [IsScalarTower F K L] [FiniteDimensional K L] :
    ∃ (p : K[X]) (P : F[X]), 0 < p.natDegree ∧ Irreducible P ∧ P.Monic ∧
      p ∣ P.map (algebraMap F K) ∧ P.natDegree = Module.finrank F K * p.natDegree ∧
      Nonempty (AdjoinRoot p ≃ₐ[K] L) := by
  have : FiniteDimensional F L := Module.Finite.trans K L
  obtain ⟨x,hx⟩ := Field.exists_primitive_element F L
  have hxK : K⟮x⟯ = ⊤ := by
    apply (IntermediateField.restrictScalars_eq_top_iff (K := F)).mp
    apply top_unique
    rw [← hx]
    exact IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_simple_self K x)
  have iF : IsIntegral F x := Algebra.IsIntegral.isIntegral _
  have iK : IsIntegral K x := Algebra.IsIntegral.isIntegral _
  refine ⟨minpoly K x,minpoly F x,minpoly.natDegree_pos iK,minpoly.irreducible iF,
    minpoly.monic iF,minpoly.dvd_map_of_isScalarTower F K x,?_,?_⟩
  · rw [← IntermediateField.adjoin.finrank iF,← IntermediateField.adjoin.finrank iK,hx,hxK,
      IntermediateField.topEquiv.toLinearEquiv.finrank_eq,
      IntermediateField.topEquiv.toLinearEquiv.finrank_eq,Module.finrank_mul_finrank]
  · exact ⟨(adjoinRootEquivAdjoin K iK).trans ((IntermediateField.equivOfEq hxK).trans
      IntermediateField.topEquiv)⟩
#print axioms seedRational_sound
#print axioms seedRational_hit
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
