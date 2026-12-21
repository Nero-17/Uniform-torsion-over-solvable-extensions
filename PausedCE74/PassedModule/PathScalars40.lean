import SearchRootScalars
namespace Q473Plus.Effect.FiniteProof
open Extend19
namespace PathScalars40
variable (K : Type) [Field K] [Encodable K]
def enumerate (n : ℕ) : K := (Encodable.decode (α := K) n).getD 0
theorem enumerate_surjective : Function.Surjective (enumerate K) := by
  intro x
  refine ⟨Encodable.encode x, ?_⟩
  simp [enumerate]
def scalars (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Encodable (F n)] :
    ∀ n, ℕ → F n
  | 0 => Extend19.scalarValue (enumerate (F 0))
  | n+1 => enumerate (F (n+1))
theorem scalars_surjective (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Encodable (F n)] :
    ∀ n, Function.Surjective (scalars F n) := by
  intro n
  cases n with
  | zero =>
    intro x
    obtain ⟨j,hj⟩ := enumerate_surjective (F 0) x
    refine ⟨scalarAtom j, ?_⟩
    simp only [scalars,Extend19.scalarValue,scalarAtom,readScalar_encode]
    simp [hj]
  | succ n => exact enumerate_surjective (F (n+1))
#print axioms scalars_surjective
end PathScalars40
end Q473Plus.Effect.FiniteProof
