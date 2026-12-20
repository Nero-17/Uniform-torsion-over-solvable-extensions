import Q473Plus.Effect.RightLattices

namespace Q473Plus.Effect.RankTables
open Matrix Module
variable {k r : ℕ}

def passesTable (c : ProductTable k) (u : Fin k → ℤ) (Y : Actions k r) : Bool :=
  decide ((∀ i j, Y i * Y j = ∑ t, c i t j • Y t) ∧ (∑ i, u i • Y i) = 1)

theorem passesTable_of_coordinates {R : Type} [Ring R]
    (b : Basis (Fin k) ℤ R) (c : ProductTable k)
    (hc : ∀ i j, b i * b j = ∑ t, c i t j • b t)
    (u : Fin k → ℤ) (hu : ∑ i, u i • b i = 1)
    {L : Type*} [AddCommGroup L] [Module R L]
    (E : L ≃+ (Fin r → ℤ)) (Y : Actions k r)
    (hY : ∀ i x, E (b i • x) = Y i *ᵥ E x) :
    passesTable c u Y = true := by
  have act (v : Fin k → ℤ) (x : L) :
      (∑ t, v t • Y t) *ᵥ E x = E ((∑ t, v t • b t) • x) := by
    rw [Matrix.sum_mulVec, Finset.sum_smul, map_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [Matrix.smul_mulVec, smul_assoc, map_zsmul, hY]
  unfold passesTable
  apply decide_eq_true
  constructor
  · intro i j
    apply Matrix.ext_of_mulVec_single
    intro l
    obtain ⟨x,hx⟩ := E.surjective (Pi.single l 1)
    rw [← hx, act, ← hc, mul_smul, hY, hY, Matrix.mulVec_mulVec]
  · apply Matrix.ext_of_mulVec_single
    intro l
    obtain ⟨x,hx⟩ := E.surjective (Pi.single l 1)
    rw [← hx, act, hu, one_smul, Matrix.one_mulVec]

end Q473Plus.Effect.RankTables
