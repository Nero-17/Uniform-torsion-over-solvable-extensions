import CommonCurrentFieldCount
namespace Q473Plus.Effect.FiniteProof.Extend19
variable (F : ℕ → Type) [∀ n, Field (F n)]
  (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1))
  (need : ∀ n, (ℕ → F n) → ℕ)

def preparedLayer : ∀ n, (ℕ → F n) × ℕ
  | 0 => (cs 0, need 0 (cs 0))
  | n+1 =>
    let prev := preparedLayer n
    let c := prefixCoeff prev.1 (cs (n+1)) (f n) prev.2
    (c, max prev.2 (need (n+1) c))

def preparedCap (n : ℕ) := (preparedLayer F cs f need n).2

theorem preparedDecode (n : ℕ) :
    layerCoeff F cs f (preparedCap F cs f need) n = (preparedLayer F cs f need n).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [layerCoeff, ih]
    rfl

theorem preparedFits (n k : ℕ) :
    need n (layerCoeff F cs f (preparedCap F cs f need) n) ≤ preparedCap F cs f need (n+k) := by
  rw [preparedDecode]
  induction k with
  | zero =>
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  | succ k ih => exact le_trans ih (le_max_left _ _)

#print axioms preparedDecode
#print axioms preparedFits
end Q473Plus.Effect.FiniteProof.Extend19
