import CommonGeometryCount
import ExactJoinTerminal19GreenbergEnvelope
import ExactJoinTerminal19GreenbergQueries
import ExactJoinLie19Slices
namespace Q473Plus.Effect.FiniteProof
open Machine
variable {I : Type} [DecidableEq I] {J : I → Type} {D : ℕ}
    [DecidableEq (wideNode J D)] [Encodable (wideNode J D)]
    {entry : ℕ → Option (wideNode J D)}
    {check : ∀ x : WidthKey I D, wideTables J x → Instruction (wideTables J x) → ℕ → Bool}
    {proj : wideNode J D → ℕ → Option (wideNode J D × List (wideNode J D))}
    {lift : wideNode J D → ℕ → Option (ℕ × wideNode J D)}
    {good : ℕ ⊕ wideNode J D → Prop} {rank : ℕ ⊕ wideNode J D → ℕ × ℕ}
    {limit : ℕ × ℕ} {a b : wideNode J D} {t d : ℕ}
local notation "Ready" => Preparation (rootCheck entry (wideRules J D check (geometricRules proj lift))) good rank limit

theorem readyLift (yes : lift a t = some (d,b)) (child : Ready (.inr b)) :
    Ready (.inr a) := by
  refine Preparation.branches (t := t) (d := d) ?_ child
  exact Bool.or_eq_true_iff.mpr (.inr (branches19Check_pass lift a t d b yes))

theorem readyProjection {fs : List (wideNode J D)}
    (yes : proj a t = some (b,fs)) (base : Ready (.inr b))
    (fibres : ∀ x ∈ fs, Ready (.inr x)) : Ready (.inr a) := by
  refine Preparation.node _ (.project (.inr b) (fs.map Sum.inr)) t ?_ ?_
  · exact Bool.or_eq_true_iff.mpr (.inl (by simp [project19Check,yes]))
  · intro y hy
    simp [plans,support,-List.mem_map] at hy
    rcases hy with rfl | hy
    · exact base
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      exact fibres x hx
#print axioms readyLift
#print axioms readyProjection
#print axioms Q473Plus.Lie.terminal19_greenberg_envelope
#print axioms Q473Plus.Lie.terminal19_greenberg_finite_queries
#print axioms Q473Plus.Lie.greenberg_output_from_local_slices
end Q473Plus.Effect.FiniteProof