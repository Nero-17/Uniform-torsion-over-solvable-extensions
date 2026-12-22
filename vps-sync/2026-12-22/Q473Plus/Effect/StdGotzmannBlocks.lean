import Q473Plus.Effect.StdBinomial
namespace Q473Plus.Effect.RankTables.StandardChart
open Polynomial

noncomputable def binSum (b : ℕ) : List ℕ → Polynomial ℚ
  | [] => 0
  | j :: l => binPoly b j + binSum (b+1) l

noncomputable def binChunk (b j : ℕ) : ℕ → Polynomial ℚ
  | 0 => 0
  | c+1 => binPoly b j + binChunk (b+1) j c

theorem binSum_low (b j : ℕ) (l : List ℕ) (h : ∀ k ∈ l, k < j) :
    (binSum b l).coeff j = 0 := by
  induction l generalizing b with
  | nil => simp [binSum]
  | cons k l ih =>
    rw [binSum,coeff_add,ih _ (fun i hi => h i (List.mem_cons_of_mem _ hi)),add_zero]
    exact coeff_eq_zero_of_natDegree_lt ((binPoly_degree b k).trans_lt (h k (by simp)))

theorem binChunk_top (b j c : ℕ) :
    (binChunk b j c).coeff j = (c : ℚ) * (j.factorial : ℚ)⁻¹ := by
  induction c generalizing b with
  | zero => simp [binChunk]
  | succ c ih =>
    rw [binChunk,coeff_add,binPoly_top,ih,Nat.cast_succ]
    ring

theorem binSplit (b j : ℕ) (l : List ℕ) (sort : l.Pairwise (· ≥ ·)) (hi : ∀ i ∈ l, i ≤ j) :
    ∃ (c : ℕ) (s : List ℕ), s.Pairwise (· ≥ ·) ∧ (∀ i ∈ s, i < j) ∧
      l.length = c + s.length ∧ binSum b l = binChunk b j c + binSum (b+c) s := by
  induction l generalizing b with
  | nil => exact ⟨0,[],by simp,by simp,by simp,by simp [binChunk]⟩
  | cons k l ih =>
    have h := List.pairwise_cons.mp sort
    by_cases e : k = j
    · subst k
      obtain ⟨c,s,hs,lo,len,eq⟩ := ih (b+1) h.2 (fun i hi' => hi i (List.mem_cons_of_mem _ hi'))
      refine ⟨c+1,s,hs,lo,by simp only [List.length_cons]; omega,?_⟩
      rw [binSum,eq,binChunk,← add_assoc,show b+1+c = b+(c+1) by omega]
    · refine ⟨0,k::l,sort,?_,by simp,by simp [binChunk]⟩
      have lt : k < j := lt_of_le_of_ne (hi k (by simp)) e
      intro i mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact lt
      exact lt_of_le_of_lt (h.1 i mem) lt

theorem binSum_bound (b j : ℕ) (l : List ℕ) (sort : l.Pairwise (· ≥ ·))
    (degree : (binSum b l).natDegree ≤ j) : ∀ i ∈ l, i ≤ j := by
  cases l with
  | nil => simp
  | cons k l =>
    have h := List.pairwise_cons.mp sort
    have hk : k ≤ j := by
      by_contra! lt
      obtain ⟨c,s,_,lo,_,eq⟩ := binSplit (b+1) k l h.2 h.1
      have z := coeff_eq_zero_of_natDegree_lt (degree.trans_lt lt)
      rw [binSum,eq,coeff_add,coeff_add,binPoly_top,binChunk_top,binSum_low _ _ _ lo] at z
      have pos : 0 < (k.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos k
      exact (ne_of_gt (by positivity : 0 < (k.factorial : ℚ)⁻¹ + ((c : ℚ) * (k.factorial : ℚ)⁻¹ + 0))) z
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact hk
    exact (h.1 i hi).trans hk
end Q473Plus.Effect.RankTables.StandardChart

