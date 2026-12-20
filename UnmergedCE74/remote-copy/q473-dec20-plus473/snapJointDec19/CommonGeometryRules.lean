import CommonFirstCount
import SearchLift19Wide
import SearchProject19Wide
import SearchRootWideEquiv
import SearchLeaf19Wide
import ExactJoinFirst19Complete
import ExactJoinLie19Output
namespace Q473Plus.Effect.FiniteProof
open Extend19 SearchProgramRoot Degree Payload Leaf19
variable {α : Type} [DecidableEq α] (proj : α → ℕ → Option (α × List α))
    (lift : α → ℕ → Option (ℕ × α))

def geometricRules (a : α) (u : Instruction (ℕ ⊕ α)) (t : ℕ) :=
  project19Check proj a u t || branches19Check lift a u t

theorem geometricSafe {K I : Type} [Field K] [CharZero K] [Encodable I]
    {J : I → Type} [∀ i, Finite (J i)] (E : ∀ i, List (MvPolynomial (J i) K))
    (D : ℕ) (occ : α → ℕ → Prop)
    (projectOK : ∀ a t b fs, proj a t = some (b,fs) → ∀ m, occ a m →
      Nonempty (Project19Fibre occ b fs m))
    (liftOK : ∀ a t d b, lift a t = some (d,b) → Branches19Tables occ a d b)
    (a : α) (u : Instruction (ℕ ⊕ α)) (t : ℕ)
    (h : geometricRules proj lift a u t = true) (m : ℕ) (hm : occ a m) :
    sampleCheck (nativeRootOccurs E D occ) m u := by
  rcases Bool.or_eq_true_iff.mp h with p | b
  · exact project19WideSafe E D occ proj projectOK a u t p m hm
  · exact branches19WideSafe E D occ lift liftOK a u t b m hm
#print axioms geometricSafe
#print axioms Q473Plus.member_fixed_complete
#print axioms Q473Plus.Lie.greenberg_output_from_grid
#print axioms Q473Plus.Lie.Grid.generic_minors
#print axioms Q473Plus.Lie.Grid.greenbergPrecision_spec
end Q473Plus.Effect.FiniteProof