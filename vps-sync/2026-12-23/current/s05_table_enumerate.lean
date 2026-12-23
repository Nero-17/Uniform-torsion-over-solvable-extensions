import Mathlib

namespace Q473.Table1506

abbrev Gram (n : ℕ) := Fin n → Fin n → ℤ
abbrev Triple (n : ℕ) := Fin n → Fin n → Fin n → ℤ

def rows (n : ℕ) (R : ℤ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (δ := fun _ : Fin n => ℤ) (fun _ => Finset.Icc (-R) R)

def squares (n : ℕ) (R : ℤ) : Finset (Gram n) :=
  Fintype.piFinset (δ := fun _ : Fin n => Fin n → ℤ) (fun _ => rows n R)

def grams (n : ℕ) (R : ℤ) : Finset (Gram n) :=
  (squares n R).filter fun g => (Matrix.of g).det ≠ 0

def triples (n : ℕ) (S : ℤ) : Finset (Triple n) :=
  Fintype.piFinset (δ := fun _ : Fin n => Gram n) (fun _ => squares n S)

def tables (n : ℕ) (R S : ℤ) : Finset (Gram n × Triple n) :=
  (grams n R).product (triples n S)

theorem mem_squares {n : ℕ} (R : ℤ) (g : Gram n) :
    g ∈ squares n R ↔ ∀ i j, |g i j| ≤ R := by
  simp only [squares, rows, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

theorem mem_grams {n : ℕ} (R : ℤ) (g : Gram n) :
    g ∈ grams n R ↔ (∀ i j, |g i j| ≤ R) ∧ (Matrix.of g).det ≠ 0 := by
  rw [grams, Finset.mem_filter, mem_squares]

theorem mem_triples {n : ℕ} (S : ℤ) (t : Triple n) :
    t ∈ triples n S ↔ ∀ i j k, |t i j k| ≤ S := by
  simp only [triples, Fintype.mem_piFinset, mem_squares]

theorem mem_tables {n : ℕ} (R S : ℤ) (g : Gram n) (t : Triple n) :
    (g, t) ∈ tables n R S ↔
      ((∀ i j, |g i j| ≤ R) ∧ (Matrix.of g).det ≠ 0) ∧
      (∀ i j k, |t i j k| ≤ S) := by
  exact Finset.mem_product.trans (and_congr (mem_grams R g) (mem_triples S t))

theorem zero_mem (R S : ℤ) (g : Gram 0) (t : Triple 0) :
    (g, t) ∈ tables 0 R S := by
  apply (mem_tables R S g t).mpr
  exact ⟨⟨fun i => Fin.elim0 i, by rw [Matrix.det_isEmpty]; exact one_ne_zero⟩, fun i => Fin.elim0 i⟩

end Q473.Table1506
