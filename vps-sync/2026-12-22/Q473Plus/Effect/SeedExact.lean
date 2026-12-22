import Q473Plus.Effect.SeedEnumeration
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Polynomial
variable (K : Type) [Field K] [Encodable K] [DecidableEq K]
open IntermediateField
noncomputable def seedRoot (i : ℕ) : AlgebraicClosure K :=
  let pair := (Encodable.decode (α := ℕ × ℕ) i).getD (0,0)
  ((seedPolynomial K pair.1).aroots (AlgebraicClosure K)).toList[pair.2]?.getD 0
theorem seedRoot_hit (x : AlgebraicClosure K) : ∃ i, seedRoot K i = x := by
  let p := minpoly K x
  have h : x ∈ (p.aroots (AlgebraicClosure K)).toList :=
    Multiset.mem_toList.mpr (Polynomial.mem_aroots.mpr
      ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x),minpoly.aeval K x⟩)
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp h
  refine ⟨Encodable.encode (Encodable.encode p.coeff,j),?_⟩
  simp only [seedRoot, Encodable.encodek, Option.getD_some, seedPolynomial_hit, hj]
noncomputable def seedExactField (i : ℕ) : IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.adjoin K {seedRoot K i}
theorem seedExactField_finite (i : ℕ) : FiniteDimensional K (seedExactField K i) := by
  exact IntermediateField.finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _)
theorem seedExactField_hit [CharZero K] (L : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K L] : ∃ i, seedExactField K i = L := by
  obtain ⟨x,hx⟩ := Field.exists_primitive_element K L
  obtain ⟨i,hi⟩ := seedRoot_hit K (L.val x)
  refine ⟨i,?_⟩
  unfold seedExactField
  rw [hi]
  apply le_antisymm
  · exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr x.property)
  · have h : (⊤ : IntermediateField K L) ≤
        (IntermediateField.adjoin K {L.val x}).comap L.val := by
      rw [← hx]
      exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
        (IntermediateField.subset_adjoin K _ (Set.mem_singleton (L.val x))))
    intro t ht
    exact h (show (⟨t,ht⟩ : L) ∈ (⊤ : IntermediateField K L) from trivial)
#print axioms seedExactField_finite
#print axioms seedExactField_hit
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
