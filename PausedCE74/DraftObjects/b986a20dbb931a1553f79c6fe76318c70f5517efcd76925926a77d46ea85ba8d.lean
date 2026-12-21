import Q473VolumeLocalHilbert

open Filter Topology Module
namespace Q473Plus.Cad

theorem marked_branch_compare {C : Type} [Fintype C]
    (marked : Finset C) (e d : C → ℕ) (m : ℕ → ℕ)
    (V : ℕ → Type) [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
    [∀ k, FiniteDimensional ℂ (V k)]
    (F : ℕ → C → Type) [∀ k i, AddCommGroup (F k i)] [∀ k i, Module ℂ (F k i)]
    [∀ k i, FiniteDimensional ℂ (F k i)]
    (split : ∀ᶠ k in atTop, Nonempty (V k ≃ₗ[ℂ] (∀ i : ↥marked, F k i.val)))
    (r : ℕ) (boundary : Polynomial ℝ) (error : C → Polynomial ℝ)
    (small : ∀ i ∈ marked, (error i).degree < (r : WithBot ℕ))
    (branch : ∀ i ∈ marked, ∀ᶠ k in atTop,
      (finrank ℂ (F k i) : ℝ) =
        ((e i * d i : ℕ) : ℝ) * boundary.eval (m k : ℝ) + (error i).eval (m k : ℝ)) :
    (∑ i ∈ marked, error i).degree < (r : WithBot ℕ) ∧
    ∀ᶠ k in atTop, (finrank ℂ (V k) : ℝ) =
      ((∑ i ∈ marked, e i * d i : ℕ) : ℝ) * boundary.eval (m k : ℝ) +
        (∑ i ∈ marked, error i).eval (m k : ℝ) := by
  classical
  constructor
  · suffices h : ∀ s : Finset C, (∀ i ∈ s, (error i).degree < (r : WithBot ℕ)) →
        (∑ i ∈ s, error i).degree < (r : WithBot ℕ) from h marked small
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha]
      exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
        (max_lt (hs a (Finset.mem_insert_self _ _))
          (ih fun i hi => hs i (Finset.mem_insert_of_mem hi)))
  · have all : ∀ᶠ k in atTop, ∀ i : ↥marked, (finrank ℂ (F k i.val) : ℝ) =
        ((e i.val * d i.val : ℕ) : ℝ) * boundary.eval (m k : ℝ) +
          (error i.val).eval (m k : ℝ) :=
      Filter.eventually_all.mpr fun i => branch i.val i.property
    filter_upwards [split, all] with k hk he
    obtain ⟨iso⟩ := hk
    rw [iso.finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum]
    simp only [he, Finset.sum_add_distrib, ← Finset.sum_mul]
    have huniv : (Finset.univ : Finset ↥marked) = marked.attach := by
      ext i
      simp
    rw [huniv, Finset.sum_attach marked (fun i => ((e i * d i : ℕ) : ℝ)),
      Finset.sum_attach marked (fun i => (error i).eval (m k : ℝ)),
      Nat.cast_sum, Polynomial.eval_finsetSum]
end Q473Plus.Cad

