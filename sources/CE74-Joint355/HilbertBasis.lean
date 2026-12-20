import HilbertRecognize
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace Q473Plus.Effect.Payload
open Matrix
variable {L : Type} [Field L] {r : ℕ}

theorem hilbertFrames {Y : Type} (V : Y → Type)
    [∀ y, AddCommGroup (V y)] [∀ y, Module L (V y)]
    [∀ y, FiniteDimensional L (V y)]
    (dim : ∀ y, Module.finrank L (V y) = r) :
    ∀ y, Nonempty (V y ≃ₗ[L] (Fin r → L)) :=
  fun y => ⟨(Module.finBasisOfFinrankEq L _ (dim y)).equivFun⟩

theorem hilbertFrameMatrices {V : Type} [AddCommGroup V] [Module L V]
    (a b : V ≃ₗ[L] (Fin r → L)) :
    ∃ A B : Matrix (Fin r) (Fin r) L, A * B = 1 ∧ B * A = 1 ∧
      (∀ v, A *ᵥ a v = b v) ∧ (∀ v, B *ᵥ b v = a v) := by
  let A := (a.symm.trans b).toLinearMap.toMatrix'
  let B := (b.symm.trans a).toLinearMap.toMatrix'
  have ha (v : V) : A *ᵥ a v = b v := by
    unfold A
    rw [LinearMap.toMatrix'_mulVec]
    change b (a.symm (a v)) = b v
    rw [a.symm_apply_apply]
  have hb (v : V) : B *ᵥ b v = a v := by
    unfold B
    rw [LinearMap.toMatrix'_mulVec]
    change a (b.symm (b v)) = a v
    rw [b.symm_apply_apply]
  refine ⟨A,B,?_,?_,ha,hb⟩
  · apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := b.surjective x
    rw [Matrix.toLin'_apply,Matrix.toLin'_apply,← mulVec_mulVec,hb,ha,one_mulVec]
  · apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := a.surjective x
    rw [Matrix.toLin'_apply,Matrix.toLin'_apply,← mulVec_mulVec,ha,hb,one_mulVec]

end Q473Plus.Effect.Payload

