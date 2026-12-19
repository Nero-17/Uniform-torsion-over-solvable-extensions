import Q473Plus.Effect.FixedCanonical
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section

set_option synthInstance.maxSize 1600

/-- The single solver in prescribed_correct is chosen before the field,
scheme, embedding, error bundle, encoded chart and requested integer. -/
def uniformLogSolver (solver : Input × ℤ →. Cut) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    (π : X ⟶ Spec (CommRingCat.of K)) {I : Type} [Fintype I]
    (g : X ⟶ projective I) (D : X.Modules),
    prescribedLog π (fixedLog π ⊤) D g solver

def uniformLogReference : Prop :=
  ∃ solver : Input × ℤ →. Cut, Partrec solver ∧ uniformLogSolver solver

structure UniformLogMachine where
  solver : Input × ℤ →. Cut
  code : Nat.Partrec.Code
  implements : Implements code solver
  correct : uniformLogSolver solver

def uniformLogMachine (ref : uniformLogReference) : UniformLogMachine :=
  let solver := ref.choose
  let h := machine_exists solver ref.choose_spec.1
  ⟨solver, h.choose, h.choose_spec, ref.choose_spec.2⟩

theorem UniformLogMachine.canonical (machine : UniformLogMachine)
    {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    (π : X ⟶ Spec (CommRingCat.of K)) {I : Type} [Fintype I]
    (g : X ⟶ projective I) (D : X.Modules) (canonical : fixedCanonical π D)
    (empty : emptyLogReference π) (n : ℕ) :
    prescribedEmpty (n := n) π D g machine.solver :=
  prescribedEmpty_of_canonical π empty D canonical g machine.solver
    (machine.correct π g D) n
end
end Q473Plus.Effect.Payload

