import CommonAllCells

namespace Q473Plus.Effect.FiniteProof.WideFibre1021
open Extend19
open scoped Classical

variable {I : Type} {J : I → Type} {D : ℕ} {x : WidthKey I D}
  {K : Type} [Field K] (c : ℕ → K) (b : baseIndex x → K)

def holds (y : pointIndex J x → K) (a : wideTables J x) : Prop :=
  satisfies (a.2.1.map (decodeEquation c)) (a.2.2.map (decodeEquation c))
    (Sum.elim b y)

private theorem positions {α : Type} (f : α → ℕ) (l : List α) :
    (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change (∑ i : Fin (l.length + 1), f ((a :: l).get i)) = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons]
    exact congrArg (f a + ·) ih

variable (qs : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
  (a : wideTables J x)


theorem partition (y : pointIndex J x → K) :
    (∑ i : Fin (wideCells J D (x := x) qs a).length, if holds c b y ((wideCells J D (x := x) qs a).get i) then 1 else 0 : ℕ) =
      if holds c b y a then 1 else 0 := by
  rw [positions (fun t : wideTables J x => if holds c b y t then 1 else 0)]
  induction qs generalizing a with
  | nil => simp [wideCells]
  | cons q qs ih =>
    rw [wideCells, List.map_append, List.sum_append, ih, ih]
    by_cases h : MvPolynomial.eval (Sum.elim b y) (decodeEquation c q) = 0
    · simp [holds, satisfies, h]
    · simp [holds, satisfies, h]

private theorem count {α : Type} (s : Finset α) (P : α → Prop) :
    (∑ i ∈ s, if P i then 1 else 0 : ℕ) = (s.filter P).card := by
  rw [← Finset.sum_filter]
  simp

theorem unique_leaf (y : pointIndex J x → K) :
    holds c b y a ↔ ∃! i : Fin (wideCells J D (x := x) qs a).length, holds c b y ((wideCells J D (x := x) qs a).get i) := by
  let P := fun i : Fin (wideCells J D (x := x) qs a).length => holds c b y ((wideCells J D (x := x) qs a).get i)
  have h := partition c b qs a y
  rw [count Finset.univ P] at h
  have hc : holds c b y a ↔ (Finset.univ.filter P).card = 1 := by
    rw [h]
    by_cases ha : holds c b y a <;> simp [ha]
  rw [hc, Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    have mem : ∀ j, P j ↔ j = i := by
      intro j
      simpa using (show j ∈ Finset.univ.filter P ↔ j ∈ ({i} : Finset _) by rw [hi])
    exact ⟨i, (mem i).mpr rfl, fun j hj => (mem j).mp hj⟩
  · rintro ⟨i, hi, hu⟩
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hu j, fun e => by subst j; exact hi⟩

variable (s : Finset (pointIndex J x → K))

noncomputable def sample (a : wideTables J x) (s : Finset (pointIndex J x → K)) : ℕ :=
  (s.filter fun y => holds c b y a).card

theorem sample_bound (bound : Fin (wideCells J D (x := x) qs a).length → ℕ)
    (hb : ∀ i, sample c b ((wideCells J D (x := x) qs a).get i) s ≤ bound i) :
    sample c b a s ≤ ∑ i, bound i := by
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i))
  simp only [sample, ← count]
  rw [Finset.sum_comm]
  exact le_of_eq (Finset.sum_congr rfl fun y _ => (partition c b qs a y).symm)

theorem empty_sample (h : ∀ y, ¬ holds c b y a) : sample c b a s = 0 := by
  simp [sample, h]

end Q473Plus.Effect.FiniteProof.WideFibre1021
