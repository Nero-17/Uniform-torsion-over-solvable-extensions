import Mathlib
namespace Q473Plus.Lie.Grid.Model
open Filter Topology
variable {p d : ℕ} [Fact p.Prime] {T : Type*} [NormedRing T]

theorem exp_matrix_tail_closed50
    (ι : Matrix (Fin d) (Fin d) ℤ_[p] →+* T) (cont : Continuous ι)
    (r : ℕ) (f : ℕ → T) (z : T) (hs : HasSum f z)
    (hd : ∀ n, 2 ≤ n → ∃ y, f n = ι ((p : ℤ_[p]) ^ r • y)) :
    ∃ y, z - (f 0 + f 1) = ι ((p : ℤ_[p]) ^ r • y) := by
  letI : CompactSpace (Matrix (Fin d) (Fin d) ℤ_[p]) :=
    inferInstanceAs (CompactSpace (Fin d → Fin d → ℤ_[p]))
  have cf : Continuous (fun y : Matrix (Fin d) (Fin d) ℤ_[p] => ι ((p : ℤ_[p]) ^ r • y)) := by
    have cs : Continuous (fun y : Matrix (Fin d) (Fin d) ℤ_[p] => (p : ℤ_[p]) ^ r • y) := by
      fun_prop
    exact cont.comp cs
  have hc : IsClosed (Set.range (fun y : Matrix (Fin d) (Fin d) ℤ_[p] =>
      ι ((p : ℤ_[p]) ^ r • y))) := (isCompact_range cf).isClosed
  change Tendsto (fun s : Finset ℕ => ∑ n ∈ s, f n) atTop (𝓝 z) at hs
  have ht : Tendsto (fun s : Finset ℕ => (∑ n ∈ s, f n) - (f 0 + f 1))
      atTop (𝓝 (z - (f 0 + f 1))) := hs.sub_const _
  have hz := hc.mem_of_tendsto ht (by
    filter_upwards [eventually_ge_atTop ({0,1} : Finset ℕ)] with s hs'
    change ∃ y, ι ((p : ℤ_[p]) ^ r • y) = (∑ n ∈ s, f n) - (f 0 + f 1)
    have hpair : ∑ n ∈ ({0,1} : Finset ℕ), f n = f 0 + f 1 := by simp
    have hdiff : (∑ n ∈ s \ ({0,1} : Finset ℕ), f n) = (∑ n ∈ s, f n) - (f 0 + f 1) := by
      rw [eq_sub_iff_add_eq, ← hpair, Finset.sum_sdiff hs']
    rw [← hdiff]
    have haux : ∀ t : Finset ℕ, (∀ n ∈ t, 2 ≤ n) →
        ∃ y, ι ((p : ℤ_[p]) ^ r • y) = ∑ n ∈ t, f n := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; exact ⟨0, by simp⟩
      | @insert n t hn ih =>
        intro hall
        obtain ⟨v, hv⟩ := hd n (hall n (Finset.mem_insert_self _ _))
        obtain ⟨w, hw⟩ := ih (fun i hi => hall i (Finset.mem_insert_of_mem hi))
        exact ⟨v+w, by rw [smul_add, map_add, Finset.sum_insert hn, hv, hw]⟩
    apply haux
    intro n hn
    have h := (Finset.mem_sdiff.mp hn).2
    simp at h
    omega)
  obtain ⟨y, hy⟩ := hz
  exact ⟨y, hy.symm⟩

end Q473Plus.Lie.Grid.Model


