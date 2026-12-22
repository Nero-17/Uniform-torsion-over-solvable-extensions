import Mathlib.Algebra.Polynomial.Roots
import Q473Plus.Effect.ActionBlock

namespace Q473Plus.Effect.Payload
open Polynomial
variable {K : Type*} [Field K]

def numericUniCode (c : ℕ → K) (k : ℕ) : List (ℕ × K) :=
  ((Encodable.decode (α := List (ℕ × ℕ)) k).getD []).map
    (fun t => (t.1, c t.2))

noncomputable def numericUni (c : ℕ → K) (k : ℕ) : Polynomial K :=
  ((numericUniCode c k).map (fun t => monomial t.1 t.2)).sum

theorem numericUni_surjective {c : ℕ → K} (hc : Function.Surjective c) :
    Function.Surjective (numericUni c) := by
  intro p
  suffices ∃ l : List (ℕ × ℕ),
      (l.map (fun t => monomial t.1 (c t.2))).sum = p by
    obtain ⟨l, hl⟩ := this
    exact ⟨Encodable.encode l, by simpa [numericUni, numericUniCode, Function.comp_def] using hl⟩
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨l, hl⟩ := hf
    obtain ⟨r, hr⟩ := hg
    exact ⟨l ++ r, by rw [List.map_append, List.sum_append, hl, hr]⟩
  | monomial n a =>
    obtain ⟨j, rfl⟩ := hc a
    exact ⟨[(n,j)], by simp⟩

end Q473Plus.Effect.Payload
