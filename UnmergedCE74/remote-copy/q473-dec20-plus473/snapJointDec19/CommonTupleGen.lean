import CommonCheckedDescent
namespace Q473Plus.Effect.Degree
open Atlas Atlas.Query
set_option maxHeartbeats 2000000

theorem tuple_generates {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] {c : ℕ} (z : Fin c → Ω)
    (y : Fin c → IntermediateField.adjoin K (Set.range z))
    (hy : ∀ i, (y i : Ω) = z i) : Algebra.adjoin K (Set.range y) = ⊤ := by
  let L := IntermediateField.adjoin K (Set.range z)
  let S := Algebra.adjoin K (Set.range y)
  have le : L.toSubalgebra ≤ S.map L.val := by
    unfold L
    rw [IntermediateField.adjoin_toSubalgebra]
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact ⟨y i, Algebra.subset_adjoin (Set.mem_range_self i), hy i⟩
  apply top_unique
  intro t _
  obtain ⟨x,hx,eq⟩ := le t.property
  exact L.val.injective eq ▸ hx

#print axioms tuple_generates
end Q473Plus.Effect.Degree
