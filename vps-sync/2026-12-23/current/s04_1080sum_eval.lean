import s04_1080sum_cover

namespace Q473.Cover1080
variable {ι : Type*}

def evalCover (D : ℤ) (charts : List ι) (run : ℕ → ι → ℕ) : ℕ :=
  (List.range D.toNat).foldr (fun k acc =>
    max (charts.map (run (k + 1))).sum acc) 0

private theorem fold_le (f : ℕ → ℕ) (l : List ℕ) (b : ℕ) :
    l.foldr (fun k acc => max (f k) acc) 0 ≤ b ↔ ∀ k ∈ l, f k ≤ b := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.foldr_cons, max_le_iff, ih, List.forall_mem_cons]

theorem evalCover_nonpos (D : ℤ) (h : D < 1) (charts : List ι) (run : ℕ → ι → ℕ) :
    evalCover D charts run = 0 := by
  unfold evalCover
  rw [show D.toNat = 0 by omega]
  rfl

theorem evalCover_empty (D : ℤ) (run : ℕ → ι → ℕ) :
    evalCover D [] run = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold evalCover
  exact (fold_le (fun k => (([] : List ι).map (run (k+1))).sum) _ _).mpr
    (fun _ _ => le_rfl)

theorem evalCover_eq [Fintype ι] (D : ℤ) (charts : List ι)
    (nd : charts.Nodup) (all : ∀ i, i ∈ charts) (run : ℕ → ι → ℕ) :
    evalCover D charts run = (Finset.Icc 1 D.toNat).sup (fun e => ∑ i, run e i) := by
  classical
  have hu : charts.toFinset = Finset.univ := by ext i; simp [all i]
  have hs (e : ℕ) : (charts.map (run e)).sum = ∑ i, run e i := by
    rw [← List.sum_toFinset (run e) nd, hu]
  have hle (b : ℕ) : evalCover D charts run ≤ b ↔
      ∀ k ∈ List.range D.toNat, (charts.map (run (k+1))).sum ≤ b :=
    fold_le (fun k => (charts.map (run (k+1))).sum) _ _
  apply le_antisymm
  · apply (hle _).mpr
    intro k hk
    rw [hs]
    have hk' := List.mem_range.mp hk
    exact Finset.le_sup (f := fun e => ∑ i, run e i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · apply Finset.sup_le
    intro e he
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp he
    have h := (hle _).mp le_rfl (e-1) (List.mem_range.mpr (by omega))
    rw [hs, Nat.sub_add_cancel lo] at h
    exact h

theorem evalCover_bound {T : Type*} [Fintype ι] (D : ℤ) (charts : List ι)
    (nd : charts.Nodup) (all : ∀ i, i ∈ charts) (run : ℕ → ι → ℕ)
    (degree : T → ℕ) (X : T → Type*) (U : ∀ t, ι → Set (X t))
    (cover : ∀ t, ∀ x : X t, ∃ i, x ∈ U t i)
    (localBound : ∀ t, 1 ≤ degree t → (degree t : ℤ) ≤ D →
      ∀ i, (U t i).Finite ∧ Nat.card (U t i) ≤ run (degree t) i)
    (t : T) (hp : 1 ≤ degree t) (hd : (degree t : ℤ) ≤ D) :
    Finite (X t) ∧ Nat.card (X t) ≤ evalCover D charts run := by
  rw [evalCover_eq D charts nd all run]
  exact (uniform_cover_bound D degree X U run cover localBound t hp hd).2

end Q473.Cover1080
