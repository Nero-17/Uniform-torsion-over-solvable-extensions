import Q473StrataTowerBoundNative99
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem prodBoundNative100 (ds : List ℕ) (M : ℕ) (hd : ∀ d ∈ ds, d ≤ M) :
    ds.prod ≤ M ^ ds.length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (hd d (by simp))
      (ih (fun a ha => hd a (List.mem_cons_of_mem _ ha)))
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
