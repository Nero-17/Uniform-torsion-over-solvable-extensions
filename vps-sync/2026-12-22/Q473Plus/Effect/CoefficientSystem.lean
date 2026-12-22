import Q473Plus.Effect.VectorSeparable
import Q473Plus.Effect.FibreFG
namespace Q473Plus.Effect.Degree
open UniformBombieriLang.BirationalTypes
variable {k K J : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [IsAlgClosed k]
    [Finite J] {e : ℕ}

theorem coefficient_system (a : Fin e → k) (E : Set (MvPolynomial J k))
    (gt : ∀ y : algebraPoints E K, GeneralType k (IntermediateField.adjoin k (Set.range y.val)))
    (z : J × Fin e → K)
    (ho : MvPolynomial.aeval (Sum.elim (algebraMap k K ∘ a) z) (separableOpen k J e) ≠ 0)
    (eq : ∀ F ∈ E, ∀ i : Fin e, MvPolynomial.aeval (Sum.elim (algebraMap k K ∘ a) z)
      ((universalResidue e F).coeff i.val) = 0) :
    (⊤ : IntermediateField k (IntermediateField.adjoin k (Set.range z))).FG ∧
      bigTensorSystem k (IntermediateField.adjoin k (Set.range z)) e := by
  refine ⟨fibre_fg k z,equation_tensor _ (monicOfVector_monic a)
    (monicOfVector_separable a z ho) (monicOfVector_degree a) E gt z ?_⟩
  simp only [monicOfVector_coeff]
  exact eq
end Q473Plus.Effect.Degree
