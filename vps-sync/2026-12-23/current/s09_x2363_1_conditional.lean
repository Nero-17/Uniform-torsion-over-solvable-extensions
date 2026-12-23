import Mathlib
namespace Q473.CE74.Product2363

def run (g : ℕ) (program : ℕ → Option ℕ) : List ℕ → ℕ → Option ℕ
  | [], a => some a
  | p :: ps, a => (program p).bind fun e => run g program ps (a * p ^ (2 * g * e))

theorem invariant (g : ℕ) (program : ℕ → Option ℕ) (e : ℕ → ℕ)
    (ps : List ℕ) (nd : ps.Nodup)
    (ok : ∀ p ∈ ps, program p = some (e p)) (a : ℕ) :
    run g program ps a = some (a * ∏ p ∈ ps.toFinset, p ^ (2 * g * e p)) := by
  induction ps generalizing a with
  | nil => simp [run]
  | cons p ps ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    have hp : p ∉ ps.toFinset := by simpa using hn
    have htail : ∀ q ∈ ps, program q = some (e q) :=
      fun q hq => ok q (List.mem_cons_of_mem _ hq)
    rw [run, ok p (by simp)]
    change run g program ps (a * p ^ (2 * g * e p)) = _
    rw [ih ht htail,
      List.toFinset_cons, Finset.prod_insert hp, Nat.mul_assoc]

theorem bound (P : ℕ → ℕ → ℕ) (e : ℕ → ℕ → ℕ → ℕ → ℕ)
    (program : ℕ → ℕ → ℕ → ℕ → Option ℕ) (g d h : ℕ) (ps : List ℕ)
    (nd : ps.Nodup) (cover : ∀ p, p ∈ ps ↔ p.Prime ∧ p ≤ P g d)
    (ok : ∀ p ∈ ps, program g d h p = some (e g d h p)) :
    run g (program g d h) ps 1 =
      some (∏ p ∈ (Finset.range (P g d + 1)).filter Nat.Prime, p ^ (2 * g * e g d h p)) := by
  have eq : ps.toFinset = (Finset.range (P g d + 1)).filter Nat.Prime := by
    ext p
    simp [cover, Nat.lt_succ_iff, and_comm]
  rw [invariant g _ (e g d h) ps nd ok, one_mul, eq]

#print axioms bound
end Q473.CE74.Product2363
