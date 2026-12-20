import Mathlib
namespace Q473Plus.Effect.Payload.HilbertSingle

abbrev Exp (n d : ℕ) := {e : Fin n → ℕ // ∑ i, e i = d}

theorem finite_exp (n d : ℕ) : Finite (Exp n d) := by
  let f : Exp n d → Fin n → Fin (d + 1) := fun e i =>
    ⟨e.val i, Nat.lt_succ_of_le (by
      exact le_trans (Finset.single_le_sum (f := e.val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) e.property.le)⟩
  apply Finite.of_injective f
  intro e e' h
  apply Subtype.ext
  funext i
  exact congrArg Fin.val (congrFun h i)

noncomputable instance expFintype (n d : ℕ) : Fintype (Exp n d) := by
  letI := finite_exp n d
  exact Fintype.ofFinite _

def step {n d : ℕ} (j : Fin n) (e : Exp n d) : Exp n (d + 1) :=
  ⟨fun i => e.val i + if j = i then 1 else 0, by
    rw [Finset.sum_add_distrib, e.property]
    simp⟩

theorem step_injective {n d : ℕ} (j : Fin n) :
    Function.Injective (step (d := d) j) := by
  intro e f h
  apply Subtype.ext
  funext i
  have hi := congrFun (congrArg Subtype.val h) i
  change e.val i + (if j = i then 1 else 0) =
    f.val i + (if j = i then 1 else 0) at hi
  exact Nat.add_right_cancel hi

def monomial {L : Type} [Field L] {n d : ℕ}
    (x : Fin n → L) (e : Exp n d) : L :=
  ∏ i, (x i) ^ (e.val i)

theorem monomial_step {L : Type} [Field L] {n d : ℕ}
    (x : Fin n → L) (j : Fin n) (e : Exp n d) :
    monomial x (step j e) = x j * monomial x e := by
  unfold monomial
  change (∏ i, x i ^ (e.val i + if j = i then 1 else 0)) = _
  simp only [pow_add, Finset.prod_mul_distrib]
  rw [mul_comm]
  congr 1
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [Ne.symm hij]
  · simp

#print axioms monomial_step
end Q473Plus.Effect.Payload.HilbertSingle
