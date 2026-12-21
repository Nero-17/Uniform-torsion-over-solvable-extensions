import Q473HilbertUnitOrbit
namespace Q473Plus.Effect.Payload
variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]

theorem hilbertMatrixUnit473 (A B : Matrix ι ι K) (hAB : A * B = 1) (hBA : B * A = 1) :
    ∃ U : (Matrix ι ι K)ˣ, U.val = A ∧ U.inv = B :=
  ⟨⟨A, B, hAB, hBA⟩, rfl, rfl⟩

end Q473Plus.Effect.Payload
