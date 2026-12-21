import Q473VolumeClopenBranchRank
open AlgebraicGeometry Module Filter Topology Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 6400000
theorem marked_projector_branch_rank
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
    (project : ∀ i k, C i → Module.End ℂ (B k i).sections)
    (total : ∀ i k (a : (B k i).sections), (∑ y : ↥(marked i), project i k y.val a) = a)
    (orthogonal : ∀ i k (y z : ↥(marked i)), y ≠ z →
      ∀ a, project i k y.val (project i k z.val a) = 0)
    (r : ℕ) (boundary : ι → Polynomial ℝ) (bd : ∀ i, (boundary i).natDegree ≤ r)
    (error : ∀ i, C i → Polynomial ℝ)
    (small : ∀ i y, y ∈ marked i → (error i y).degree < (r : WithBot ℕ))
    (branch : ∀ i y, y ∈ marked i → ∀ᶠ k in atTop,
      (finrank ℂ (LinearMap.range (project i k y)) : ℝ) = ((e i y * d i y : ℕ) : ℝ) *
      (boundary i).eval (m k : ℝ) + (error i y).eval (m k : ℝ))
    (t : ℝ) (ht : (∑ i, ((r+1).factorial : ℝ) *
      (((∑ y ∈ marked i, e i y * d i y : ℕ) : ℝ) * (boundary i).coeff r)) < t) :
    ∀ᶠ k in atTop,
      let f := LinearMap.pi fun v : ι => LinearMap.pi fun j : J =>
        ((Ideal.span ({x v j ^ m k} : Set Γ(Z, W j))).restrictScalars ℂ).mkQ.comp (chart k j)
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (LinearMap.range f) < t := by
  classical
  refine marked_clopen_branch_rank Z W hZ w hm x chart generic matching hx B marked e d
    (fun i k y => LinearMap.range (project i k y))
    (fun i k y => (project i k y.val).rangeRestrict)
    (fun i k y => (LinearMap.range (project i k y.val)).subtype)
    ?_ ?_ ?_ r boundary bd error small ?_ t ht
  · intro i k a h
    refine (total i k a).symm.trans (Finset.sum_eq_zero fun y _ => ?_)
    exact congrArg Subtype.val (h y)
  · intro i k y a
    apply Subtype.ext
    change project i k y.val a.val = a.val
    obtain ⟨b, hb⟩ := a.property
    refine Eq.trans ?_ (total i k a.val)
    symm
    apply Fintype.sum_eq_single y
    intro z hz
    rw [← hb]
    exact orthogonal i k z y hz b
  · intro i k y z h a
    apply Subtype.ext
    change project i k y.val a.val = 0
    obtain ⟨b, hb⟩ := a.property
    rw [← hb]
    exact orthogonal i k y z h b

  · intro i y hy
    exact branch i y hy

#print axioms marked_projector_branch_rank
end Q473Plus.Cad

