import SearchRootSylvester
import SearchRootUSub
namespace Q473Plus.Effect.FiniteProof.Extend19
open Polynomial Degree
variable {ι K : Type} [Field K]

def openU (ι : Type) (mul : ℕ → ℕ → ℕ) (nat sgn : ℕ → ℕ) (d : ℕ) :=
  detCode mul sgn (d+(d-1)) (sylvesterU mul nat (monicU ι d (nat 1)) d (d-1))

theorem decodeOpenU (c : ℕ → K) (mul : ℕ → ℕ → ℕ) (nat sgn : ℕ → ℕ)
    (hm : ∀ a b, c (mul a b) = c a * c b) (hn : ∀ i, c (nat i) = i)
    (hs : ∀ i, c (sgn i) = (-1)^i) (d : ℕ) :
    decodeEquation c (openU ι mul nat sgn d) = separableOpen K ι d := by
  rw [openU,decodeDetCode c mul sgn hm hs,decodeSylvesterU c mul nat hm hn,
    evalMonicU c (nat 1) (by simp [hn])]
  rfl

#print axioms decodeOpenU
end Q473Plus.Effect.FiniteProof.Extend19
