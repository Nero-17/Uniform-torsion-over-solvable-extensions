import Mathlib

namespace Q473.Adjoin1912

variable (k : Type*) [Field k] [Finite k] {E : Type*} [Field E]
    [Algebra k E] [Algebra.IsAlgebraic k E] {H : Type*} [Finite H]

theorem lift_generate_card (χ : H → E) :
    let L := IntermediateField.adjoin k (Set.range χ)
    (∃ ψ : H → L, ∀ h, (ψ h : E) = χ h) ∧
    (∀ ψ : H → L, (∀ h, (ψ h : E) = χ h) →
      IntermediateField.adjoin k (Set.range ψ) = ⊤) ∧
    FiniteDimensional k L ∧ Finite L ∧
    Nat.card L = Nat.card k ^ Module.finrank k L := by
  classical
  let L := IntermediateField.adjoin k (Set.range χ)
  letI : FiniteDimensional k L := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := k) x).isIntegral)
  let e := (Module.finBasis k L).equivFun.toEquiv
  refine ⟨⟨fun h => ⟨χ h, IntermediateField.subset_adjoin k _ ⟨h, rfl⟩⟩,
    fun _ => rfl⟩, ?_, inferInstance, Finite.of_injective e e.injective, ?_⟩
  · intro ψ hψ
    let M := IntermediateField.adjoin k (Set.range ψ)
    have hle : L ≤ M.map L.val := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨h, rfl⟩
      exact ⟨ψ h, IntermediateField.subset_adjoin k _ ⟨h, rfl⟩, hψ h⟩
    apply top_unique
    intro x _
    obtain ⟨y, hy, he⟩ := hle x.property
    have hxy : y = x := Subtype.ext he
    exact hxy ▸ hy
  · change Nat.card L = Nat.card k ^ Module.finrank k L
    rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]

end Q473.Adjoin1912
