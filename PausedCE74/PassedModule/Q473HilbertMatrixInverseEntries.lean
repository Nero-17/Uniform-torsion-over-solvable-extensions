import Q473HilbertMatrixUnit
namespace Q473Plus.Effect.Payload
variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]

theorem hilbertMatrixInverseEntries473 (A B : Matrix ι ι K) :
    (A * B = 1 ∧ B * A = 1) ↔
      (∀ i j, (∑ k, A i k * B k j) = if i = j then 1 else 0) ∧
      (∀ i j, (∑ k, B i k * A k j) = if i = j then 1 else 0) := by
  constructor
  · rintro ⟨hAB, hBA⟩
    constructor
    · intro i j
      simpa only [Matrix.mul_apply, Matrix.one_apply] using
        congrArg (fun M : Matrix ι ι K => M i j) hAB
    · intro i j
      simpa only [Matrix.mul_apply, Matrix.one_apply] using
        congrArg (fun M : Matrix ι ι K => M i j) hBA
  · rintro ⟨hAB, hBA⟩
    constructor
    · ext i j
      simpa only [Matrix.mul_apply, Matrix.one_apply] using hAB i j
    · ext i j
      simpa only [Matrix.mul_apply, Matrix.one_apply] using hBA i j

end Q473Plus.Effect.Payload
