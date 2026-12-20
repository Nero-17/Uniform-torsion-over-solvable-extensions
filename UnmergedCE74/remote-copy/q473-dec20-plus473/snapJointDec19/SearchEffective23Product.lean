import SearchEffective23Sum
namespace Q473Plus.Effect.FiniteProof.RationalCode

def product23 (f : ℕ → Code) (n : ℕ) : Code :=
  Nat.rec (motive := fun _ => Code) ((1,0),0) (fun i t => mul t (f i)) n

theorem value_product23 (f : ℕ → Code) (n : ℕ) :
    value (product23 f n) = ∏ i ∈ Finset.range n, value (f i) := by
  induction n with
  | zero => simp [product23, value]
  | succ n ih =>
    change value (mul (product23 f n) (f n)) = _
    rw [value_mul, ih, Finset.prod_range_succ]

open Primrec
variable {α : Type} [Primcodable α]
theorem product23_rec {f : α → ℕ → Code} {n : α → ℕ}
    (hf : Primrec₂ f) (hn : Primrec n) :
    Primrec (fun a => product23 (f a) (n a)) :=
  Primrec.nat_rec' (h := fun a t => mul t.2 (f a t.1))
    hn (Primrec.const ((1,0),0))
    (mul_rec.comp (snd.comp snd) (hf.comp fst (fst.comp snd)))

#print axioms product23_rec
#print axioms value_product23
end Q473Plus.Effect.FiniteProof.RationalCode
