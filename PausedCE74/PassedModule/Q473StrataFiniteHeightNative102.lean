import Q473StrataRecursiveRootNative100
import Q473StrataProdPowerNative100
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem finiteHeightNative102 {ι : Type*} [Finite ι] (ds : ι → List ℕ)
    (O : ι → Type) (n M : ℕ) (hM : 1 ≤ M) (hd : ∀ i, ∀ d ∈ ds i, d ≤ M)
    (cert : ∀ i, recursiveRootNative100 n (ds i) (O i)) :
    ∃ H : ℕ, ∀ i : ι, Finite (O i) ∧ Nat.card (O i) ≤ M ^ H * n := by
  classical
  letI := Fintype.ofFinite ι
  let H := Finset.univ.sup (fun i : ι => (ds i).length)
  refine ⟨H, ?_⟩
  intro i
  obtain ⟨hf, hc⟩ := recursiveRootBoundNative100 n (ds i) (O i) (cert i)
  have hl : (ds i).length ≤ H :=
    Finset.le_sup (f := fun j : ι => (ds j).length) (Finset.mem_univ i)
  refine ⟨hf, hc.trans ?_⟩
  exact Nat.mul_le_mul_right n
    ((prodBoundNative100 (ds i) M (hd i)).trans (Nat.pow_le_pow_right hM hl))
#print axioms finiteHeightNative102
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
