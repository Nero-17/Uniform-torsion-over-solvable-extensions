import HilbertLineScheme

namespace Q473Plus.Effect.Payload.HilbertParameterCode
open CategoryTheory AlgebraicGeometry

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

theorem pivotPoint_ratios {j : Fin m} {v x : Fin m → L}
    (hv : v j ≠ 0) (hx : x j ≠ 0)
    (h : pivotPoint K j v = pivotPoint K j x) :
    ∀ i, v i / v j = x i / x j := by
  intro i
  by_cases hi : i = j
  · subst i
    rw [div_self hv, div_self hx]
  unfold pivotPoint at h
  have he := Spec.map_injective h
  let t : {i : Fin m // i ≠ j} := ⟨i, hi⟩
  have ht := congrArg (fun f : CommRingCat.of (MvPolynomial {i : Fin m // i ≠ j} K) ⟶
      CommRingCat.of L => f.hom (MvPolynomial.X t)) he
  change MvPolynomial.eval₂Hom (algebraMap K L)
      (fun a : {i : Fin m // i ≠ j} => v a.val / v j) (MvPolynomial.X t) =
    MvPolynomial.eval₂Hom (algebraMap K L)
      (fun a : {i : Fin m // i ≠ j} => x a.val / x j) (MvPolynomial.X t) at ht
  simpa [t] using ht

theorem pivotPoint_minor {j : Fin m} {v x : Fin m → L}
    (hv : v j ≠ 0) (hx : x j ≠ 0)
    (h : pivotPoint K j v = pivotPoint K j x) :
    ∀ i k, v i * x k = x i * v k := by
  have e (i : Fin m) : v i * x j = x i * v j :=
    (div_eq_div_iff hv hx).mp (pivotPoint_ratios hv hx h i)
  intro i k
  apply mul_right_cancel₀ hx
  calc
    v i * x k * x j = v i * x j * x k := mul_right_comm _ _ _
    _ = x i * v j * x k := by rw [e i]
    _ = x i * (x k * v j) := by rw [mul_assoc, mul_comm (v j)]
    _ = x i * v k * x j := by rw [← e k, mul_assoc]

end Q473Plus.Effect.Payload.HilbertParameterCode
