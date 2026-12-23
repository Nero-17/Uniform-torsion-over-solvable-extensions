import Mathlib

namespace Q473.CE74.Normalization

theorem dvd_to_val {K ι : Type*} [Field K] (R : Subring K) (v : K → ℚ)
    (mul : ∀ a b : K, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b)
    (integral : ∀ a : K, a ≠ 0 → (a ∈ R ↔ 0 ≤ v a))
    (δ : R) (hδ : δ ≠ 0) (X : Matrix ι ι R)
    (x : (ι → K) →ₗ[K] (ι → K)) (e : ι → ι → K)
    (coord : ∀ i j, (X i j).val = x (e j) i)
    (a d : ι) (hn : X a d ≠ 0) (all : ∀ i j, X a d ∣ X i j) (hd : X a d ∣ δ) :
    let c := (X a d).val
    c ≠ 0 ∧ x (e d) a = c ∧
      (∀ i j, x (e j) i ≠ 0 → v c ≤ v (x (e j) i)) ∧ v c ≤ v δ.val := by
  intro c
  have hc : c ≠ 0 := fun h => hn (Subtype.ext h)
  have bound (y : R) (hy : y.val ≠ 0) (dvd : X a d ∣ y) : v c ≤ v y.val := by
    obtain ⟨q, hq⟩ := dvd
    have eq : y.val = c * q.val := congrArg Subtype.val hq
    have nz : q.val ≠ 0 := by
      intro hz
      exact hy (by rw [eq, hz, mul_zero])
    have nonneg := (integral q.val nz).mp q.property
    rw [eq, mul c q.val hc nz]
    exact le_add_of_nonneg_right nonneg
  refine ⟨hc, (coord a d).symm, ?_, bound δ (fun h => hδ (Subtype.ext h)) hd⟩
  intro i j
  rw [← coord i j]
  exact fun h => bound _ h (all i j)

end Q473.CE74.Normalization
