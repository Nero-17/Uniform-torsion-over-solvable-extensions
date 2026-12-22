import Q473Plus.Effect.BasisTraceCode
namespace Q473Plus.Effect
open NumberField
variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {r : ℕ}
  (b : Module.Basis (Fin r) ℤ (𝓞 K))
  (M : Fin r → Matrix (Fin r) (Fin r) ℤ)

def integralTableCheck (v : Fin r → K) : Bool :=
  decide (∀ i j : Fin r, ∑ k, (M i k j : K) * v k = v i * v j)

theorem integralTableCheck_iff (v : Fin r → K) (hv : ∀ i, v i = (b i : K)) :
    integralTableCheck M v = true ↔ ∀ i, M i = Algebra.leftMulMatrix b (b i) := by
  unfold integralTableCheck
  rw [decide_eq_true_eq]
  have col (i j : Fin r) :
      (∑ k, (M i k j : K) * v k = v i * v j) ↔
        (fun k => M i k j) = fun k => b.repr (b i * b j) k := by
    simpa [traceColumnTest, traceColumn] using
      traceColumnTest_iff b v hv i j (Encodable.encode (fun k => M i k j))
  constructor
  · intro h i
    ext k j
    rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    exact congrFun ((col i j).mp (h i j)) k
  · intro h i j
    apply (col i j).mpr
    funext k
    rw [h i, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    rfl

theorem integralTableCheck_generated (v : Fin r → K) (hv : ∀ i, v i = (b i : K)) :
    ∃ hit : ∀ i j, ∃ n, traceColumnTest v i j n = true,
      integralTableCheck (basisMatrixCode v hit) v = true := by
  obtain ⟨hit, ht, _⟩ := basisMatrixCode_correct b v hv
  exact ⟨hit, (integralTableCheck_iff b _ v hv).mpr ht⟩
end Q473Plus.Effect
