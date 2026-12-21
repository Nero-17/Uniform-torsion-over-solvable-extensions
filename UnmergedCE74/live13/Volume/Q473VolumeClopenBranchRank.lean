import Q473VolumePartsEquiv
open AlgebraicGeometry Module Filter Topology Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
theorem marked_clopen_branch_rank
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
    (res : ∀ i k, ∀ y : ↥(marked i), (B k i).sections →ₗ[ℂ] F i k y.val)
    (extend : ∀ i k, ∀ y : ↥(marked i), F i k y.val →ₗ[ℂ] (B k i).sections)
    (sep : ∀ i k a, (∀ y, res i k y a = 0) → a = 0)
    (own : ∀ i k y a, res i k y (extend i k y a) = a)
    (other : ∀ i k y z, y ≠ z → ∀ a, res i k y (extend i k z a) = 0)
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
  refine marked_branch_local_rank Z W hZ w hm x chart generic matching hx B
    marked e d F ?_ r boundary bd error small branch t ht
  intro i
  exact Filter.Eventually.of_forall fun k =>
    volume_parts_equiv (res i k) (extend i k) (sep i k) (own i k) (other i k)

#print axioms marked_clopen_branch_rank
end Q473Plus.Cad
