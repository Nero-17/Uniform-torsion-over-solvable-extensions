import Mathlib

open Module
namespace Q473.CE74

theorem ray_vanishing_codim {K V ι : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype ι]
    (m : ℕ) (F : ι → ℕ → Submodule K V)
    (T : ι → ℕ → Type*) [∀ i j, AddCommGroup (T i j)]
    [∀ i j, Module K (T i j)] [∀ i j, FiniteDimensional K (T i j)]
    (zero : ∀ i, F i 0 = ⊤)
    (res : ∀ i j, j < m → F i j →ₗ[K] T i j)
    (exactness : ∀ i j (h : j < m),
      (LinearMap.ker (res i j h)).map (F i j).subtype = F i (j+1)) :
    finrank K (V ⧸ (⨅ i, F i m)) ≤
      ∑ i, ∑ j ∈ Finset.range m, finrank K (T i j) := by
  classical
  have each (i : ι) (n : ℕ) (hn : n ≤ m) :
      finrank K (V ⧸ F i n) ≤ ∑ j ∈ Finset.range n, finrank K (T i j) := by
    induction n with
    | zero =>
      have h := (F i 0).finrank_quotient_add_finrank
      rw [zero i, finrank_top] at h
      rw [zero i, Finset.range_zero, Finset.sum_empty]
      omega
    | succ n ih =>
      specialize ih (by omega)
      have h := (res i n hn).finrank_range_add_finrank_ker
      have b := (LinearMap.range (res i n hn)).finrank_le
      have e : finrank K (F i (n+1)) = finrank K (LinearMap.ker (res i n hn)) := by
        rw [← exactness i n hn]
        exact ((LinearMap.ker (res i n hn)).equivMapOfInjective (F i n).subtype (F i n).subtype_injective).finrank_eq.symm
      have a := (F i n).finrank_quotient_add_finrank
      have c := (F i (n+1)).finrank_quotient_add_finrank
      rw [Finset.sum_range_succ]
      omega
  let f := LinearMap.pi (fun i => (F i m).mkQ)
  have eq : LinearMap.ker f = ⨅ i, F i m := by
    ext x
    simp [f, LinearMap.mem_ker, funext_iff, Submodule.mem_iInf]
  rw [← eq, f.quotKerEquivRange.finrank_eq]
  refine (LinearMap.range f).finrank_le.trans ?_
  rw [Module.finrank_pi_fintype]
  exact Finset.sum_le_sum fun i _ => each i m le_rfl

end Q473.CE74
#print axioms Q473.CE74.ray_vanishing_codim
