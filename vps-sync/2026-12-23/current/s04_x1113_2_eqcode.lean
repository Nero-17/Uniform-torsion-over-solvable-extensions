import Mathlib

noncomputable section
namespace Q473.S04.EquationCode
open MvPolynomial

abbrev Code (k : Type*) (d : ℕ) := List (k × List (Fin (d+1)))

variable {k : Type*} [Field k] {d : ℕ}

def term (a : k) : List (Fin (d+1)) → MvPolynomial (Fin (d+1)) k
  | [] => C a
  | i :: is => term a is * X i

def decode (c : Code k d) : MvPolynomial (Fin (d+1)) k :=
  (c.map (fun t => term t.1 t.2)).sum

def value (x : Fin (d+1) → k) (c : Code k d) : k :=
  eval x (decode c)

theorem timesVar (i : Fin (d+1)) (c : Code k d) :
    decode (c.map (fun t => (t.1, i :: t.2))) = decode c * X i := by
  induction c with
  | nil => simp [decode]
  | cons t ts ih =>
    unfold decode at ih ⊢
    simp only [List.map_cons, List.sum_cons, term, add_mul, ih]

theorem represent (p : MvPolynomial (Fin (d+1)) k) :
    ∃ c : Code k d, decode c = p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨[(a, [])], by simp [decode, term]⟩
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a ++ b, by simp [decode, List.sum_append]⟩
  | mul_X p i hp =>
    obtain ⟨a, rfl⟩ := hp
    exact ⟨_, timesVar i a⟩

theorem representList (ps : List (MvPolynomial (Fin (d+1)) k)) :
    ∃ cs : List (Code k d), cs.map decode = ps := by
  induction ps with
  | nil => exact ⟨[], rfl⟩
  | cons p ps ih =>
    obtain ⟨c, rfl⟩ := represent p
    obtain ⟨cs, rfl⟩ := ih
    exact ⟨c :: cs, rfl⟩

theorem simultaneous (closedPart openPart : List (MvPolynomial (Fin (d+1)) k)) :
    ∃ a b : List (Code k d), a.map decode = closedPart ∧ b.map decode = openPart ∧
      ∀ x : Fin (d+1) → k,
        ((∀ c ∈ a, value x c = 0) ↔ (∀ p ∈ closedPart, eval x p = 0)) ∧
        ((∃ c ∈ b, value x c ≠ 0) ↔ (∃ p ∈ openPart, eval x p ≠ 0)) := by
  obtain ⟨a, rfl⟩ := representList closedPart
  obtain ⟨b, rfl⟩ := representList openPart
  refine ⟨a, b, rfl, rfl, ?_⟩
  intro x
  simp [List.mem_map, value]

end Q473.S04.EquationCode
