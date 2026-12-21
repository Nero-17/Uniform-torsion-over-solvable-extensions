import L02

namespace Audit.M02

variable {R M ι κ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Fintype ι] [Fintype κ]

theorem phase_lattice (p : R) (v : ι → κ → M) (c : ι → κ → ℕ)
    (e : ℕ → ι → κ → ℕ) (start period : ℕ)
    (phase : ∀ i j, (∃ b : ℕ, ∀ n ≥ b, e (n + period) i j = e n i j) ∨
      (∀ a : ℕ, ∃ b : ℕ, ∀ n ≥ b, a ≤ e n i j))
    (isolate : ∀ n ≥ start, ∀ i j, p ^ (c i j) • v i j ∈
      Submodule.span R (Set.range (fun k => ∑ l, p ^ (e n k l) • v k l))) :
    ∃ b : ℕ, ∀ n ≥ b, ∀ m : ℕ, Submodule.span R
      (Set.range (fun i => ∑ j, p ^ (e (n + m * period) i j) • v i j)) =
      Submodule.span R (Set.range (fun i => ∑ j, p ^ (e n i j) • v i j)) := by
  let I := Submodule.span R (Set.range (fun z : ι × κ => p ^ (c z.1 z.2) • v z.1 z.2))
  have deep : ∀ i j, ∃ a : ℕ, p ^ a • v i j ∈ I := by
    intro i j
    exact ⟨c i j, Submodule.subset_span ⟨(i,j), rfl⟩⟩
  have inner : ∀ n ≥ start, I ≤ Submodule.span R
      (Set.range (fun i => ∑ j, p ^ (e n i j) • v i j)) := by
    intro n hn
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩, rfl⟩
    exact isolate n hn i j
  obtain ⟨b, hb⟩ := Audit.L02.normalized_products_periodic p I v e start period deep phase inner
  refine ⟨b, ?_⟩
  intro n hn m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact (hb (n + m * period) (by omega)).trans ih

open Matrix

theorem phase_basis_matrix {K δ : Type*} [Field K] [Fintype δ] [DecidableEq δ]
    [Algebra R K] (A B : Matrix δ δ K) (p : K) (t : ℕ → δ → ℕ)
    (U : ℕ → Submodule R (δ → K)) (N : ℕ → Set (δ → K))
    (n period : ℕ) (fixed : ∀ m : ℕ, U (n + m * period) = U n)
    (basis : (U n : Set (δ → K)) = Set.range (fun x : δ → R =>
      B *ᵥ (fun i => algebraMap R K (x i))))
    (scale : ∀ h, N h = (fun y => A *ᵥ (diagonal (fun i => p ^ t h i) *ᵥ y)) ''
      (U h : Set (δ → K))) :
    ∀ m : ℕ, N (n + m * period) = Set.range (fun x : δ → R =>
      (A * diagonal (fun i => p ^ t (n + m * period) i) * B) *ᵥ
        (fun i => algebraMap R K (x i))) := by
  intro m
  rw [scale, fixed m, basis, ← Set.range_comp]
  simp only [Function.comp_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]

end Audit.M02
