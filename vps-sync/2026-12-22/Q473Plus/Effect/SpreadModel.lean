import Mathlib
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem spread_irreducible_model (A : Type) [CommRing A] [IsDomain A]
    {k Ω J : Type} [Field k] [Algebra A k] [IsFractionRing A k] [Field Ω] [Algebra k Ω]
    (F : MvPolynomial J k) (irr : Irreducible (MvPolynomial.map (algebraMap k Ω) F)) :
    ∃ (G : MvPolynomial J A) (a : A), a ≠ 0 ∧
      MvPolynomial.map (algebraMap A k) G = C (algebraMap A k a) * F ∧
      0 < G.totalDegree ∧
      Irreducible (MvPolynomial.map (algebraMap k Ω) (MvPolynomial.map (algebraMap A k) G)) := by
  obtain ⟨⟨G,⟨b,hb⟩⟩,eq⟩ := IsLocalization.surj
    ((nonZeroDivisors A).map (C (σ := J))) F
  obtain ⟨a,ha,rfl⟩ := hb
  change F * MvPolynomial.map (algebraMap A k) (C a) = MvPolynomial.map (algebraMap A k) G at eq
  rw [map_C,mul_comm] at eq
  have irrG : Irreducible (MvPolynomial.map (algebraMap k Ω) (MvPolynomial.map (algebraMap A k) G)) := by
    rw [← eq,map_mul,map_C,mul_comm]
    exact (irreducible_mul_isUnit ((isUnit_iff_ne_zero.mpr
      ((map_ne_zero (algebraMap k Ω)).mpr (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ha))).map C)).mpr irr
  refine ⟨G,a,nonZeroDivisors.ne_zero ha,eq.symm,Nat.pos_of_ne_zero ?_,irrG⟩
  intro h
  have hc := totalDegree_eq_zero_iff_eq_C.mp h
  rw [hc,map_C,map_C] at irrG
  by_cases hz : algebraMap k Ω (algebraMap A k (G.coeff 0)) = 0
  · exact irrG.ne_zero (by rw [hz,map_zero])
  exact irrG.not_isUnit ((isUnit_iff_ne_zero.mpr hz).map C)

#print axioms spread_irreducible_model
end Q473Plus.Effect.Atlas.Query
