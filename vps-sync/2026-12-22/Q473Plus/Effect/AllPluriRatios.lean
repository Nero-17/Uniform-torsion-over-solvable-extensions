import Q473Plus.Effect.LinearSystemSections

namespace Q473Plus.Effect.Atlas
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def allPluriRatios (S : Set K) : Set K :=
  {z | ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ z = a / b}

theorem all_pluri_ratios_set (k : Type) [Field k] [Algebra k K] (S : Set K)
    (d : K) (hd : d ∈ S) (hne : d ≠ 0) :
    IntermediateField.adjoin k (allPluriRatios S) =
      IntermediateField.adjoin k (pluriRatios S d) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro z ⟨a,ha,b,hb,_,rfl⟩
    have h (x : K) (hx : x ∈ S) : x / d ∈ IntermediateField.adjoin k (pluriRatios S d) :=
      IntermediateField.subset_adjoin k _ ⟨x,hx,rfl⟩
    rw [← div_div_div_cancel_right₀ hne a b]
    exact div_mem (h a ha) (h b hb)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro z ⟨a,ha,rfl⟩
    exact IntermediateField.subset_adjoin k _ ⟨a,ha,d,hd,hne,rfl⟩

theorem all_pluri_ratios (S : Submodule k K) (d : K) (hd : d ∈ S) (hne : d ≠ 0) :
    IntermediateField.adjoin k (allPluriRatios (S : Set K)) =
      IntermediateField.adjoin k (pluriRatios (S : Set K) d) :=
  all_pluri_ratios_set k _ d hd hne

end Q473Plus.Effect.Atlas
