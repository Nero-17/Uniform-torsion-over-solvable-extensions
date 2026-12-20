import HilbertSeparated
import Mathlib.AlgebraicGeometry.Morphisms.Proper

namespace Q473Plus.Effect.FiniteProof.Project19
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload
set_option synthInstance.maxSize 5200

variable {K : Type} [Field K] (F : GeometricFamily K)

theorem hilbertProperSeparatedInput [IsProper F.π] [IsSeparated F.t] :
    IsSeparated F.π ∧ F.B.IsSeparated := by
  refine ⟨inferInstance, (Scheme.isSeparated_iff _).mpr ?_⟩
  rw [← terminal.comp_from F.t]
  infer_instance

theorem hilbertProperAffineInput [IsProper F.π]
    (h : ∃ A : CommRingCat.{0}, Nonempty (F.B ≅ Spec A)) :
    IsSeparated F.π ∧ F.B.IsSeparated := by
  obtain ⟨A, ⟨e⟩⟩ := h
  letI : IsAffine F.B := isAffine_of_isAffineHom e.hom
  exact ⟨inferInstance, inferInstance⟩

theorem hilbertProperPowers [IsProper F.π] [IsSeparated F.t] (n : ℕ) :
    (F.powers.W n).IsSeparated := by
  letI : F.B.IsSeparated := (hilbertProperSeparatedInput F).2
  exact hilbertSeparated F n

end Q473Plus.Effect.FiniteProof.Project19
