import Q473VolumeBranchCompare
open AlgebraicGeometry Module Filter Topology Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
theorem marked_branch_local_rank
    (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z] [Algebra ℂ Z.functionField]
    {J ι : Type} [Finite J] [Fintype ι]
    (W : J → Z.Opens) [∀ j, Nonempty (W j)] [∀ j, Algebra ℂ Γ(Z, W j)]
    (hZ : ∀ j (z : ℂ), Z.germToFunctionField (W j) (algebraMap ℂ Γ(Z, W j) z) =
      algebraMap ℂ Z.functionField z)
    (w : ℕ → J → Z.functionFieldˣ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (x : ι → ∀ j, Γ(Z, W j))
    {A : ℕ → Type} [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)]
    [∀ k, FiniteDimensional ℂ (A k)]
    (chart : ∀ k j, A k →ₗ[ℂ] Γ(Z, W j)) (generic : ∀ k, A k →ₗ[ℂ] Z.functionField)
    (matching : ∀ k t j, genericSection Z W (w k) j (hZ j) (chart k j t) = generic k t)
    (hx : ∀ v i, x v i ≠ 0) [∀ v i, IsNoetherianRing (Fibre (x v) i)]
    (B : ∀ k v, BoundaryAtlas (chart k) (x v) (m k))
    [∀ k v, FiniteDimensional ℂ (B k v).sections]
    {C : ι → Type} [∀ i, Fintype (C i)] (marked : ∀ i, Finset (C i))
    (e d : ∀ i, C i → ℕ)
    (F : ∀ i, ℕ → C i → Type) [∀ i k y, AddCommGroup (F i k y)]
    [∀ i k y, Module ℂ (F i k y)] [∀ i k y, FiniteDimensional ℂ (F i k y)]
    (split : ∀ i, ∀ᶠ k in atTop, Nonempty ((B k i).sections ≃ₗ[ℂ]
      (∀ y : ↥(marked i), F i k y.val)))
    (r : ℕ) (boundary : ι → Polynomial ℝ) (bd : ∀ i, (boundary i).natDegree ≤ r)
    (error : ∀ i, C i → Polynomial ℝ)
    (small : ∀ i y, y ∈ marked i → (error i y).degree < (r : WithBot ℕ))
    (branch : ∀ i y, y ∈ marked i → ∀ᶠ k in atTop,
      (finrank ℂ (F i k y) : ℝ) = ((e i y * d i y : ℕ) : ℝ) *
      (boundary i).eval (m k : ℝ) + (error i y).eval (m k : ℝ))
    (t : ℝ) (ht : (∑ i, ((r+1).factorial : ℝ) *
      (((∑ y ∈ marked i, e i y * d i y : ℕ) : ℝ) * (boundary i).coeff r)) < t) :
    ∀ᶠ k in atTop,
      let f := LinearMap.pi fun v : ι => LinearMap.pi fun j : J =>
        ((Ideal.span ({x v j ^ m k} : Set Γ(Z, W j))).restrictScalars ℂ).mkQ.comp (chart k j)
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (LinearMap.range f) < t := by
  classical
  have cmp := fun i => marked_branch_compare (marked i) (e i) (d i) m
    (fun k => ↥(B k i).sections) (F i) (split i) r (boundary i) (error i) (small i) (branch i)
  let p := fun i => Polynomial.C ((∑ y ∈ marked i, e i y * d i y : ℕ) : ℝ) *
    boundary i + ∑ y ∈ marked i, error i y
  refine marked_local_rank_hilbert Z W hZ w hm x chart generic matching hx B p r ?_ ?_ t ?_
  · intro i
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_le _ _).trans (bd i))
      (Polynomial.natDegree_le_of_degree_le (cmp i).1.le))
  · intro i
    filter_upwards [(cmp i).2] with k hk
    simpa only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using hk
  · have hc (i : ι) := Polynomial.coeff_eq_zero_of_degree_lt (cmp i).1
    simpa only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, hc, add_zero] using ht
end Q473Plus.Cad
