import Mathlib

namespace Q473.S08.L2091

open Polynomial

/-- The finite set includes the chosen inverse as well as the entries of u, P and Q.
The last clause applies to every monic descent to the common localization. -/
theorem conditional {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
    (S : Set L) [Finite S] (hS : ∀ x ∈ S, IsAlgebraic K x) :
    let E := IntermediateField.adjoin K S
    FiniteDimensional K E ∧ Algebra.IsSeparable K E ∧
      ∃ b : PowerBasis K E, ∃ f : K[X],
        f = minpoly K b.gen ∧ f.Monic ∧ 0 < f.natDegree ∧
        Nonempty (AdjoinRoot f ≃ₐ[K] E) ∧
        ∀ (R : Type*) [CommRing R] [Nontrivial R] (ι : R →+* K)
          (g : R[X]), g.Monic → g.map ι = f →
          Module.Free R (AdjoinRoot g) ∧ Module.Finite R (AdjoinRoot g) ∧
          (∃ c : PowerBasis R (AdjoinRoot g), c.gen = AdjoinRoot.root g ∧
            c.dim = f.natDegree) ∧ 0 < Module.finrank R (AdjoinRoot g) := by
  let E := IntermediateField.adjoin K S
  letI hfin : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin (S := S) fun x hx => (hS x hx).isIntegral
  let b := Field.powerBasisOfFiniteOfSeparable K E
  let f := minpoly K b.gen
  have hm : f.Monic := minpoly.monic b.isIntegral_gen
  have hp : 0 < f.natDegree := minpoly.natDegree_pos b.isIntegral_gen
  refine ⟨hfin, inferInstance, b, f, rfl, hm, hp, ?_, ?_⟩
  · exact ⟨(AdjoinRoot.powerBasis hm.ne_zero).equivOfMinpoly b
      (AdjoinRoot.minpoly_powerBasis_gen_of_monic hm hm.ne_zero)⟩
  · intro R _ _ ι g hg he
    have hd : g.natDegree = f.natDegree := (hg.natDegree_map ι).symm.trans
      (congrArg Polynomial.natDegree he)
    refine ⟨hg.free_adjoinRoot, hg.finite_adjoinRoot,
      ⟨AdjoinRoot.powerBasis' hg, rfl, hd⟩, ?_⟩
    rw [(AdjoinRoot.powerBasis' hg).finrank]
    change 0 < g.natDegree
    exact hp.trans_eq hd.symm

end Q473.S08.L2091
