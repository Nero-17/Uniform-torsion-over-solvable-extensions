import Mathlib.Computability.Partrec

namespace SearchEffective23Min

noncomputable def first (test : ℕ → ℕ → Bool) (x : ℕ) : Part ℕ :=
  Nat.rfind (fun n => Part.some (test x n))

theorem recursive {test : ℕ → ℕ → Bool} (h : Computable₂ test) :
    Partrec (first test) := by
  exact Partrec.rfind (p := fun x n => Part.some (test x n)) h

theorem specification (test : ℕ → ℕ → Bool) (x n : ℕ) :
    n ∈ first test x ↔ test x n = true ∧ ∀ m < n, test x m = false := by
  unfold first
  refine (Nat.mem_rfind (p := fun i => Part.some (test x i)) (n := n)).trans ?_
  constructor
  · intro h
    exact ⟨h.1.snd, fun m hm => (h.2 hm).snd⟩
  · intro h
    exact ⟨⟨trivial, h.1⟩, fun {m} hm => ⟨trivial, h.2 m hm⟩⟩

theorem terminates (test : ℕ → ℕ → Bool) (x : ℕ) :
    (first test x).Dom ↔ ∃ n, test x n = true := by
  unfold first
  refine (Nat.rfind_dom (p := fun i => Part.some (test x i))).trans ?_
  constructor
  · rintro ⟨n, hn, _⟩
    exact ⟨n, hn.snd⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, ⟨trivial, hn⟩, fun {_} _ => trivial⟩

end SearchEffective23Min
