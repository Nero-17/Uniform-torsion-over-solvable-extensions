import s09_x2363_0
import s09_x2363_1_conditional

namespace Q473.X2363
open Q473.CE74.Product2363

def enumerate (n : ℕ) : List ℕ :=
  (List.range (n + 1)).filter (fun p => decide p.Prime)

theorem enumerate_exact (n : ℕ) : (enumerate n).toFinset = primes n := by
  ext p
  simp [enumerate, primes]

theorem enumerate_nodup (n : ℕ) : (enumerate n).Nodup :=
  List.nodup_range.filter _

variable (P : ℕ → ℕ → ℕ) (Valid : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (solve : ∀ g d h p : ℕ, 0 < g → 0 < d → Nat.Prime p →
      {e : ℕ // Valid g d h p e})

/-- The prime solver is called only on the enumerated primes. -/
def computeBound (g d h : ℕ) (hg : 0 < g) (hd : 0 < d) : Option ℕ :=
  run g (fun p => some (exponent P Valid solve g d h hg hd p))
    (enumerate (P g d)) 1

theorem computeBound_correct (g d h : ℕ) (hg : 0 < g) (hd : 0 < d) :
    computeBound P Valid solve g d h hg hd =
      some (Q473.X2363.bound P Valid solve g d h hg hd) ∧
    ∀ p ∈ enumerate (P g d), Valid g d h p (exponent P Valid solve g d h hg hd p) := by
  constructor
  · unfold computeBound
    rw [invariant g _ (exponent P Valid solve g d h hg hd) _ (enumerate_nodup _)
      (fun _ _ => rfl), one_mul, enumerate_exact]
    rfl
  · intro p hp
    have hm : p ∈ primes (P g d) := by
      rw [← enumerate_exact, List.mem_toFinset]
      exact hp
    exact exponent_correct P Valid solve g d h hg hd p
      (mem_primes.mp hm).1 (mem_primes.mp hm).2

theorem computeBound_empty (g d h : ℕ) (hg : 0 < g) (hd : 0 < d)
    (empty : primes (P g d) = ∅) :
    computeBound P Valid solve g d h hg hd = some 1 := by
  rw [(computeBound_correct P Valid solve g d h hg hd).1]
  simp [Q473.X2363.bound, empty]

end Q473.X2363
