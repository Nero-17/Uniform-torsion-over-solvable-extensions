import Mathlib
namespace Q473Plus.Effect.FiniteProof
/-- Set-theoretic enumeration in a fixed algebraic closure. -/
theorem enumerate_subfields (K : Type) [Field K] [NumberField K] [Countable K] :
    ∃ e : ℕ → {L : IntermediateField K (AlgebraicClosure K) // FiniteDimensional K L},
      Function.Surjective e := by
  classical
  letI : Encodable (Polynomial K) := Encodable.ofCountable _
  let root (i : ℕ) : AlgebraicClosure K :=
    let pair := (Encodable.decode (α := Polynomial K × ℕ) i).getD (0,0)
    (pair.1.aroots (AlgebraicClosure K)).toList[pair.2]?.getD 0
  have onto (x : AlgebraicClosure K) : ∃ i, root i = x := by
    let p := minpoly K x
    have h : x ∈ (p.aroots (AlgebraicClosure K)).toList :=
      Multiset.mem_toList.mpr (Polynomial.mem_aroots.mpr
        ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x),minpoly.aeval K x⟩)
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp h
    exact ⟨Encodable.encode (p,j),by simp only [root,Encodable.encodek,Option.getD_some,hj]⟩
  refine ⟨fun i => ⟨IntermediateField.adjoin K {root i},
    IntermediateField.finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _)⟩,?_⟩
  rintro ⟨L,hL⟩
  letI : FiniteDimensional K L := hL
  obtain ⟨x,hx⟩ := Field.exists_primitive_element K L
  obtain ⟨i,hi⟩ := onto (L.val x)
  refine ⟨i,Subtype.ext ?_⟩
  change IntermediateField.adjoin K {root i} = L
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

#print axioms enumerate_subfields
end Q473Plus.Effect.FiniteProof
