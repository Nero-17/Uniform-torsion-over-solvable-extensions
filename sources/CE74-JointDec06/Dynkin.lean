import Mathlib

namespace Q473.DynkinDepth

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem cancel_word (p : K) (hp : p ≠ 0) (D : AddSubgroup V)
    (stable : ∀ x ∈ D, p • x ∈ D)
    (a j f l d : ℕ) (hj : 3 ≤ j) (hf : f ≤ j) (hl : l ≤ j) (hd : d ≤ j)
    (c : K) (w : V) (hw : ∃ x ∈ D, w = p ^ (a + 12 * (j - 2)) • x)
    (hc : ∀ x ∈ D, (p ^ (f + l + d) * c) • x ∈ D) :
    ∃ x ∈ D, c • w = p ^ (a + 3) • x := by
  obtain ⟨x, hx, rfl⟩ := hw
  have hs : ∀ n : ℕ, p ^ n • ((p ^ (f + l + d) * c) • x) ∈ D := by
    intro n
    induction n with
    | zero => simpa using hc x hx
    | succ n ih => rw [pow_succ', mul_smul]; exact stable _ ih
  let n := 12 * (j - 2) - (3 + f + l + d)
  refine ⟨_, hs n, ?_⟩
  have he : a + 12 * (j - 2) = a + 3 + n + (f + l + d) := by unfold n; omega
  rw [he, pow_add, pow_add, ← mul_smul, ← mul_smul, ← mul_smul]
  congr 1
  ring

theorem commutator_tail [TopologicalSpace V] (p : K) (hp : p ≠ 0)
    (D E : AddSubgroup V) (stable : ∀ x ∈ D, p • x ∈ D)
    (a : ℕ) (closed : IsClosed (E : Set V))
    (depth : ∀ x ∈ D, p ^ (a + 3) • x ∈ E)
    {ι : Type*} (s : ℕ → Finset ι) (c : ℕ → ι → K) (w : ℕ → ι → V)
    (hw : ∀ n, ∀ i ∈ s n, ∃ x ∈ D, w n i = p ^ (a + 12 * (n + 1)) • x)
    (hc : ∀ n, ∀ i ∈ s n, ∃ f l d : ℕ, f ≤ n + 3 ∧ l ≤ n + 3 ∧ d ≤ n + 3 ∧
      ∀ x ∈ D, (p ^ (f + l + d) * c n i) • x ∈ D)
    (logComm bracket : V)
    (expansion : HasSum (fun n => ∑ i ∈ s n, c n i • w n i)
      (logComm - p ^ a • bracket)) :
    logComm - p ^ a • bracket ∈ E := by
  apply closed.mem_of_tendsto expansion
  exact Filter.Eventually.of_forall fun t => E.sum_mem fun n _ => E.sum_mem fun i hi => by
    obtain ⟨f,l,d,hf,hl,hd,h⟩ := hc n i hi
    obtain ⟨x,hx,he⟩ := cancel_word p hp D stable a (n + 3) f l d
      (by omega) hf hl hd (c n i) (w n i) (hw n i hi) h
    rw [he]
    exact depth x hx

end Q473.DynkinDepth
