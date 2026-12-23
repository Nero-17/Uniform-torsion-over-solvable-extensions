import Mathlib

namespace Q473.CE74.SignedClosed528

abbrev Index (n : ℕ) := Fin n ⊕ Fin n

def wt {n : ℕ} : Index n → ℤ
  | .inl i => (i.val : ℤ) + 1
  | .inr i => -((i.val : ℤ) + 1)

variable {p n : ℕ} [Fact p.Prime]

def V (n : ℕ) (x : PadicInt p) (a : ℤ) : Prop :=
  x ≠ 0 → a ≤ (n : ℤ) * (x : Padic p).valuation

def Q (v : ℤ) (X : Matrix (Index n) (Index n) (PadicInt p)) : Prop :=
  ∀ i j, V n (X i j) (v - (wt j - wt i))

private theorem exists_cut (hn : 3 ≤ n) (a : ℤ) :
    ∃ k : ℕ, a ≤ (n : ℤ) * k := by
  refine ⟨a.toNat, ?_⟩
  have h : (1 : ℤ) ≤ n := by omega
  have t := mul_le_mul_of_nonneg_right h (Int.natCast_nonneg a.toNat)
  rw [one_mul] at t
  exact le_trans (by omega) t

noncomputable def cut (hn : 3 ≤ n) (a : ℤ) : ℕ := Nat.find (exists_cut hn a)

theorem cut_le (hn : 3 ≤ n) (a : ℤ) (k : ℕ) :
    cut hn a ≤ k ↔ a ≤ (n : ℤ) * k := by
  constructor
  · intro h
    have t : a ≤ (n : ℤ) * cut hn a := Nat.find_spec (exists_cut hn a)
    exact t.trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (Int.natCast_nonneg n))
  · exact fun h => Nat.find_min' (exists_cut hn a) h

theorem cut_nonpos (hn : 3 ≤ n) {a : ℤ} (ha : a ≤ 0) : cut hn a = 0 :=
  Nat.eq_zero_of_le_zero ((cut_le hn a 0).mpr (by simpa using ha))

theorem V_iff_dvd (hn : 3 ≤ n) (x : PadicInt p) (a : ℤ) :
    V n x a ↔ (p : PadicInt p) ^ cut hn a ∣ x := by
  by_cases hx : x = 0
  · simp [hx, V]
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx,
    cut_le, V, PadicInt.valuation_coe]
  exact ⟨fun h => h hx, fun h _ => h⟩

theorem V_of_dvd (n k : ℕ) (x : PadicInt p) (h : (p : PadicInt p) ^ k ∣ x) :
    V n x ((n : ℤ) * k) := by
  intro hx
  have t := (PadicInt.mem_span_pow_iff_le_valuation x hx k).mp
    (Ideal.mem_span_singleton.mpr h)
  rw [PadicInt.valuation_coe]
  exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr t) (Int.natCast_nonneg n)

def group (p : ℕ) [Fact p.Prime] (hn : 3 ≤ n) (v : ℤ) :
    AddSubgroup (Matrix (Index n) (Index n) (PadicInt p)) where
  carrier := {X | Q v X}
  zero_mem' := by
    intro i j
    simp [V]
  add_mem' := by
    intro X Y hX hY i j
    rw [Matrix.add_apply, V_iff_dvd hn]
    exact dvd_add ((V_iff_dvd hn _ _).mp (hX i j)) ((V_iff_dvd hn _ _).mp (hY i j))
  neg_mem' := by
    intro X hX i j
    rw [Matrix.neg_apply, V_iff_dvd hn, dvd_neg]
    exact (V_iff_dvd hn _ _).mp (hX i j)

theorem carrier_eq (hn : 3 ≤ n) (v : ℤ) :
    (group p hn v : Set (Matrix (Index n) (Index n) (PadicInt p))) = {X | Q v X} := rfl

theorem dec (p : ℕ) [Fact p.Prime] (hn : 3 ≤ n) : Antitone (group p hn) := by
  intro v w h X hX i j hx
  exact (show v - (wt j - wt i) ≤ w - (wt j - wt i) by omega).trans (hX i j hx)

theorem closed_V (p : ℕ) [Fact p.Prime] (hn : 3 ≤ n) (a : ℤ) :
    IsClosed {x : PadicInt p | V n x a} := by
  have e : {x : PadicInt p | V n x a} =
      Set.range (fun c : PadicInt p => (p : PadicInt p) ^ cut hn a * c) := by
    ext x
    rw [Set.mem_setOf_eq, V_iff_dvd hn]
    exact ⟨fun ⟨c,h⟩ => ⟨c,h.symm⟩,fun ⟨c,h⟩ => ⟨c,h.symm⟩⟩
  rw [e]
  exact (isCompact_range (by fun_prop :
    Continuous (fun c : PadicInt p => (p : PadicInt p) ^ cut hn a * c))).isClosed

theorem closed (p : ℕ) [Fact p.Prime] (hn : 3 ≤ n) (v : ℤ) :
    IsClosed (group p hn v : Set (Matrix (Index n) (Index n) (PadicInt p))) := by
  rw [carrier_eq]
  unfold Q
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
  exact (closed_V p hn (v - (wt j - wt i))).preimage
    (show Continuous (fun X : Matrix (Index n) (Index n) (PadicInt p) => X i j) by
      exact (continuous_apply j).comp (continuous_apply i))

end Q473.CE74.SignedClosed528
