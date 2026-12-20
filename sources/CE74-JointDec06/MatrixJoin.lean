import SharpJoin
import Red
import Primitive

namespace Q473.CE74

theorem no_line_matrix_lifts {R K k : Type*} [CommRing R] [Field K] [Field k]
    {m : ℕ} (hm : 2 ≤ m) (f : R →+* K) (hf : Function.Injective f)
    (hval : ∀ x y : K, (∃ r : R, x = f r * y) ∨ (∃ r : R, y = f r * x))
    (ρ : R →+* k) (p : R) (hp : ρ p = 0) (t : R) (ht : f t ≠ 0)
    (B : Fin m → Fin m → Matrix (Fin m) (Fin m) R)
    (v : Fin m → K) (hv : ∃ i, v i ≠ 0) :
    ¬ ∀ i j, ∃ a : K, Matrix.mulVec
      ((1 + t • (Matrix.single i j (1 : R) + p • B i j)).map f) v = a • v := by
  intro lines
  obtain ⟨s, u, hs, hu, he⟩ := Q473.primitive_representative f hf hval v hv
  apply no_line_of_lifted_units hm f hf ρ t ht u s (hu.symm ▸ isUnit_one)
    (fun i j => Matrix.mulVec (Matrix.single i j (1 : R) + p • B i j) u)
    (reduce_perturbed_units ρ p hp u B)
  intro i j
  obtain ⟨a, ha⟩ := lines i j
  refine ⟨a, fun l => ?_⟩
  let A := 1 + t • (Matrix.single i j (1 : R) + p • B i j)
  have aux : f (A.mulVec u l) * v s = a * f (u l) * v s := by
    calc
      _ = (A.map f).mulVec v l := by
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul,
          Matrix.map_apply]
        apply Finset.sum_congr rfl
        intro b _
        rw [mul_assoc, ← he b]
      _ = _ := by
        change Matrix.mulVec (A.map f) v l = _
        exact (congrFun ha l).trans (by simp only [Pi.smul_apply, smul_eq_mul,
          mul_assoc, ← he l])
  simpa only [A, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] using mul_right_cancel₀ hs aux

end Q473.CE74
