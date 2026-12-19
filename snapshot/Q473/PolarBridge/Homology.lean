import Q473.ModelBridge.Homology
import Q473.ModelBridge.Actual

namespace Q473.PolarBridge

open Q473.Main Q473.ModelBridge Q473.PrimeBridge Q473.Rank

/-- A finite catalogue of homology actions of actual members. The rings
are their geometric endomorphism rings. Each member supplies its own
exclusion of geometric CM factors in the passage to repeated blocks. -/
theorem finite_member_homology_models {g d : ℕ} {H : Member g d → Type}
    [∀ i, AddCommGroup (H i)] [∀ i, Module.Free ℤ (H i)] [∀ i, Module.Finite ℤ (H i)]
    (ρ : ∀ i : Member g d, MemberOrder i →+* Module.End ℤ (H i))
    (faithful : ∀ i, Function.Injective (ρ i))
    (rank : ∀ i, Module.finrank ℤ (H i) = 2 * g)
    (s : Set (Member g d)) (hs : s.Finite)
    (rings : ∀ i : Member g d, ∃ j ∈ s, Nonempty (MemberOrder i ≃+* MemberOrder j))
    (jz : ∀ j ∈ s, JordanZassenhaus.{1} (MemberOrder j) (Fin (2 * g)))
    (decomp : ∀ i : Member g d, SplitHomology i.variety
      (fun a : MemberOrder i => matrixAction (ρ i) (homologyCoordinates (rank i)) a)) :
    letI : ∀ i : Member g d, Module.Free ℤ (MemberOrder i) :=
      fun i => (endomorphismOrder_free_finite (ρ i) (faithful i)).1
    letI : ∀ i : Member g d, Module.Finite ℤ (MemberOrder i) :=
      fun i => (endomorphismOrder_free_finite (ρ i) (faithful i)).2
    let h := fun i => homologyCoordinates (rank i)
    ∃ (T : Type) (_ : Fintype T) (j : T → Member g d),
      (∀ i, ∃ t, Realises ρ h i (j t)) ∧
      ∀ t (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
        (x : Fin (Module.finrank ℤ (MemberOrder (j t))) → K),
        HasRepeatedBlocks (linComb (basisMatrices ρ h (j t)) x) := by
  exact finite_homology_models (g := g) (ι := Member g d)
    (R := fun i => MemberOrder i) (H := H) ρ faithful rank s hs rings jz
    (member_regular ρ (fun i => homologyCoordinates (rank i)) decomp)

end Q473.PolarBridge
