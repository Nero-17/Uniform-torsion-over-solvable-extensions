import Q473Plus.Effect.ChartDescentRegular
namespace Q473Plus.Effect
variable {k S J : Type} [Field k] [Field S] [Algebra k S]

theorem chart_power_regular (A : J → Subalgebra k S) (h t : J → Sˣ)
    (B : Subalgebra k S) (H : S) {I : Type} (idx : I → J)
    (pivot : ∀ j, H = (↑(h (idx j)) : S)⁻¹)
    (f : I → B) (nz : ∀ j, (f j : S) ≠ 0) (cover : Ideal.span (Set.range f) = ⊤)
    (refinement : ∀ j, A (idx j) ≤ Algebra.adjoin k (insert (f j : S)⁻¹ (B : Set S)))
    (m : ℕ) (v : S) (hv : v ∈ chartSpace A h t (m,0)) :
    v / H^m ∈ B := by
  apply regular_descent B f nz cover
  intro j
  apply refinement j
  rw [pivot j,inv_pow,div_inv_eq_mul]
  simpa [chartFactor] using hv (idx j)
end Q473Plus.Effect
