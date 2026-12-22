import Q473Plus.Effect.SeedFactor
import Q473Plus.Effect.SeedRational
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Polynomial IntermediateField
set_option maxHeartbeats 1800000
def seedPrimeTest (P : ℤ[X]) : Bool :=
  decide (0 < seedDegree P ∧ P.coeff (seedDegree P) = 1) && !seedComposite P
theorem seedPrimeTest_spec (P : ℤ[X]) :
    seedPrimeTest P = true ↔ P.Monic ∧ Irreducible (P.map (algebraMap ℤ ℚ)) := by
  simp only [seedPrimeTest,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    seedDegree_eq,Polynomial.coeff_natDegree]
  constructor
  · rintro ⟨⟨pos,hm⟩,hh⟩
    have h1 : P ≠ 1 := fun h => by simp [h] at pos
    exact ⟨hm,(seedComposite_spec P hm h1).mp hh⟩
  · rintro ⟨hm,hi⟩
    have h1 : P ≠ 1 := fun h => hi.not_isUnit (by simp [h])
    have hpos : 0 < P.natDegree := by
      by_contra! he
      exact h1 (hm.natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero he))
    exact ⟨⟨hpos,hm⟩,(seedComposite_spec P hm h1).mpr hi⟩
variable (K : Type) [Field K] [NumberField K]
theorem seedIntegral_sound (p : K[X]) (P : ℤ[X]) (hp : 0 < p.natDegree)
    (good : seedPrimeTest P = true) (dv : p ∣ P.map (algebraMap ℤ K))
    (deg : P.natDegree = Module.finrank ℚ K * p.natDegree) : Irreducible p := by
  obtain ⟨hm,hi⟩ := (seedPrimeTest_spec P).mp good
  apply seedRational_sound ℚ K p _ hp hi (hm.map _)
  · rw [Polynomial.map_map,← IsScalarTower.algebraMap_eq]
    exact dv
  · rwa [hm.natDegree_map]
theorem seedIntegral_of_generator (L : Type) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] (x : L) (hint : IsIntegral ℤ x)
    (hx : ℚ⟮x⟯ = ⊤) :
    ∃ (p : K[X]) (P : ℤ[X]), 0 < p.natDegree ∧ seedPrimeTest P = true ∧
      p ∣ P.map (algebraMap ℤ K) ∧ P.natDegree = Module.finrank ℚ K * p.natDegree ∧
      Nonempty (AdjoinRoot p ≃ₐ[K] L) := by
  have hxK : K⟮x⟯ = ⊤ := by
    apply (IntermediateField.restrictScalars_eq_top_iff (K := ℚ)).mp
    apply top_unique
    rw [← hx]
    exact IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_simple_self K x)
  have iF : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral _
  have iK : IsIntegral K x := Algebra.IsIntegral.isIntegral _
  have he := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  refine ⟨minpoly K x,minpoly ℤ x,minpoly.natDegree_pos iK,?_,
    minpoly.dvd_map_of_isScalarTower ℤ K x,?_,?_⟩
  · apply (seedPrimeTest_spec _).mpr
    exact ⟨minpoly.monic hint,by rw [← he]; exact minpoly.irreducible iF⟩
  · rw [← (minpoly.monic hint).natDegree_map (algebraMap ℤ ℚ),← he,
      ← IntermediateField.adjoin.finrank iF,← IntermediateField.adjoin.finrank iK,hx,hxK,
      IntermediateField.topEquiv.toLinearEquiv.finrank_eq,
      IntermediateField.topEquiv.toLinearEquiv.finrank_eq,Module.finrank_mul_finrank]
  · exact ⟨(adjoinRootEquivAdjoin K iK).trans ((IntermediateField.equivOfEq hxK).trans
      IntermediateField.topEquiv)⟩
#print axioms seedIntegral_sound
#print axioms seedIntegral_of_generator
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
