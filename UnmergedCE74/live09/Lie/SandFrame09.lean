import BettiQuotient07
import Q473.Limit.IsogenyInput
import Q473Plus.Effect.CatalogCorners
import Q473Plus.Lie.CurriedLattice
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.Limit Q473.Rank
open CornerTransport Q473Plus.Lie.Nearby Matrix
theorem sand_frame09 {p m d r n t k : ℕ} [Fact p.Prime]
    {R H : Type} [Ring R] [Module.Free ℤ R] [Module.Finite ℤ R] [AddCommGroup H]
    (ρ : R →+* Module.End ℤ H) (b : H ≃ₗ[ℤ] (Fin n → ℤ))
    (comparison : ComplexComparisonAll) (ss : GroundSemisimplicity)
    (rankCap : ℕ) (catalog : (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ j : ProductEntry (2*m) d, ∃ u ≤ rankCap,
      ∃ E : Coordinates (1 : productOrder j) u, regularCoefficients E ∈ catalog u)
    (estimate : ∀ u ≤ rankCap, ∀ s, EuclideanVolumeEstimate u s)
    (U : Subgroup (GeneralLinearGroup (Fin n) ℤ_[p])) (ht : t ≤ m)
    (quot : letI := padicBlockAction p (Fin n) (GeneralLinearGroup (Fin n) ℤ_[p]) r
      ∀ S : Set ↥(padicLattice p (Fin r × Fin n)),
        (∃ V : AddSubgroup (Fin r × Fin n → ZMod (p ^ k)),
          ∀ x, padicReduction p (Fin r × Fin n) k x ∈ V ↔ x ∈ S) →
        (∀ z ∈ U, Set.MapsTo (z • ·) S S) →
        ∃ j : ProductEntry (2*m) d, ActualQuotient j.variety ρ b S k t) :

    ∀ W : AddSubgroup (Fin r → Fin n → ℤ_[p]),
      (∀ x : Fin r → Fin n → ℤ_[p], (p : ℤ_[p])^k • x ∈ W) →
      (∀ z ∈ U, ∀ x ∈ W, (fun i => z.val *ᵥ x i) ∈ W) →
      ∃ j : ProductEntry (2*m) d,
        ActualQuotient j.variety ρ b (curriedLattice p W) k t ∧
        ∃ (π t' α : Module.End ℤ_[p] (Fin r × Fin n → ℤ_[p]))
          (e : ℕ) (c : Fin r → Fin r → Fin (Module.finrank ℤ R) → ℤ_[p]),
          Nat.card ((Fin r × Fin n → ℤ_[p]) ⧸ α.range) = p^e ∧
          p^e ≤ candidateBound rankCap m catalog ∧
          (∀ x, t' (π x) = (p : ℤ_[p])^k • x) ∧
          (∀ y, π (t' y) = (p : ℤ_[p])^k • y) ∧
          (LinearMap.ker (torsionReduction (p^k) π)).comap
            (multipleLattice ℤ_[p] (Fin r × Fin n → ℤ_[p]) (p^k)).mkQ = LinearMap.range t' ∧
          (∀ x, x ∈ LinearMap.range t' ↔ Function.curry x ∈ W) ∧
          (∀ z : Fin r → Fin n → ℤ_[p], z ∈ W ↔
            ∃ y, π (Function.uncurry z) = (p : ℤ_[p])^k • y) ∧
          (∀ x, integralBlockAction (fun s => matrixAction ρ b (Module.finBasis ℤ R s))
            (RingHom.id ℤ_[p]) c x = t' (α x)) := by
  intro W full stable
  obtain ⟨j,hj,iso⟩ := betti_quotient_joint07 ρ b comparison ss rankCap catalog
    coverage estimate U ht quot W full stable
  obtain ⟨π,t',α,e,c,left,right,order,bound,mark,comp⟩ := iso
  have cancel : Function.Injective (fun x : Fin r × Fin n → ℤ_[p] => (p^k : ℕ) • x) := by
    intro x y h
    funext i
    have hi : (p^k : ℕ) • x i = (p^k : ℕ) • y i := congrFun h i
    rw [nsmul_eq_mul, nsmul_eq_mul] at hi
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (pow_ne_zero k (Fact.out : p.Prime).ne_zero)) hi
  have kernel := preimage_reduced_kernel π t' cancel left right
  have marked (x : Fin r × Fin n → ℤ_[p]) : x ∈ LinearMap.range t' ↔ Function.curry x ∈ W := by
    rw [← kernel]
    change torsionReduction (p^k) π ((multipleLattice ℤ_[p] (Fin r × Fin n → ℤ_[p]) (p^k)).mkQ x) = 0 ↔ _
    rw [mark]
    change Function.curry ((padicLatticeEquiv p (Fin r × Fin n)).symm
      (padicLatticeEquiv p (Fin r × Fin n) x)) ∈ W ↔ _
    rw [Equiv.symm_apply_apply]
  refine ⟨j,hj,π,t',α,e,c,order,bound,?_,?_,kernel,marked,?_,comp⟩
  · intro x
    rw [left, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  · intro y
    rw [right, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  · intro z
    change Function.curry (Function.uncurry z) ∈ W ↔ _
    rw [← marked, ← kernel]
    change torsionReduction (p^k) π ((multipleLattice ℤ_[p] (Fin r × Fin n → ℤ_[p]) (p^k)).mkQ
      (Function.uncurry z)) = 0 ↔ _
    rw [torsionReduction_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      mem_multipleLattice_iff]
    exact exists_congr fun y => by rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]; exact eq_comm

#print axioms sand_frame09
end Q473Plus.Effect.RankTables
