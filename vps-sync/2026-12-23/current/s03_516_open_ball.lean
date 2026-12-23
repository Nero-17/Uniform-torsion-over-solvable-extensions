import Mathlib

namespace Q473.CE74.Open516

abbrev Block (p n : ℕ) [Fact p.Prime] :=
  Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (PadicInt p)

variable (p n k : ℕ) [Fact p.Prime]

def congruence : Set (Block p n) :=
  {g | ∀ i j, (p : PadicInt p)^k ∣ (g - 1) i j}

theorem open_congruence : IsOpen (congruence p n k) := by
  have aux : ∀ x : PadicInt p, (p : PadicInt p)^k ∣ x ↔
      ‖x‖ < (p : ℝ)^(-(k : ℤ) + 1) := by
    intro x
    rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow,
      PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]
  unfold congruence
  simp only [aux, Set.setOf_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  have h : Continuous (fun g : Block p n => (g - 1) i j) :=
    (continuous_id.sub continuous_const).matrix_elem i j
  exact isOpen_lt h.norm continuous_const

theorem one_mem : (1 : Block p n) ∈ congruence p n k := by
  simp [congruence]

theorem relative_open (G : Set (Block p n)) :
    IsOpen {g : G | g.val ∈ congruence p n k} :=
  (open_congruence p n k).preimage continuous_subtype_val

end Q473.CE74.Open516
