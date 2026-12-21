import NearbyEigenProjectionNative30
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.Limit Q473.Rank
open CornerTransport Q473Plus.Lie.Nearby Q473Plus.Lie.Grid.Model Matrix
theorem nearby_marked_copy_native30 {p m d r n t k : ℕ} [Fact p.Prime]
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
        ∃ j : ProductEntry (2*m) d, ActualQuotient j.variety ρ b S k t)
    {O V : Type} [CommRing O] [Algebra ℤ_[p] O] [CommRing V] [IsDomain V]
    (φ : O →+* V) (hp : (p : V) ≠ 0)
    (total : ∀ a b : O, a ∣ b ∨ b ∣ a)
    (localUnit : ∀ a : O, IsUnit (φ a) → IsUnit a)
    (β : Module.Basis (Fin r) ℤ_[p] O)
    (w : Fin n → O) (i : Fin n) (hi : w i = 1)
    (W : Subgroup (GeneralLinearGroup (Fin n) ℤ_[p]))
    (inc : U.map (Units.map ((PadicInt.toZModPow (p := p) k).mapMatrix
      (m := Fin n)).toMonoidHom) ≤ W.map (Units.map
        ((PadicInt.toZModPow (p := p) k).mapMatrix (m := Fin n)).toMonoidHom))
    (eigen : ∀ u ∈ W, ∃ z : O, u.val.map (algebraMap ℤ_[p] O) *ᵥ w = z • w)
    (nonunit : ¬ IsUnit (p : V))
    (D : ℕ → Subgroup (GeneralLinearGroup (Fin n) ℤ_[p])) (sub : ∀ h, D h ≤ U)
    (i' : Fin n) (copy : Fin n → Fin n)
    (marked : ∀ (z : Fin n), (∃ s, matrixAction ρ b (Module.finBasis ℤ R s) i z ≠ 0) →
      ∀ s, matrixAction ρ b (Module.finBasis ℤ R s) i' (copy z) =
        matrixAction ρ b (Module.finBasis ℤ R s) i z ∧
        matrixAction ρ b (Module.finBasis ℤ R s) i (copy z) = 0) :
    k ≤ 2 * Nat.log p (candidateBound rankCap m catalog) := by
  obtain ⟨N,mem,q,hq,c,hc⟩ := nearby_eigen_projection_native30 ρ b comparison ss
    rankCap catalog coverage estimate U ht quot φ hp total localUnit β w i hi W inc
    eigen nonunit D sub
  let A := fun s => matrixAction ρ b (Module.finBasis ℤ R s)
  let j := φ.comp (algebraMap ℤ_[p] O)
  let F := columnBlock j (fun a => φ (β a)) (nearbyBlocks12 A c)
  have support (l : Fin r) (z : Fin n) (hz : F l i z ≠ 0) : ∃ s, A s i z ≠ 0 := by
    by_contra! hall
    apply hz
    unfold F
    rw [nearby_column_linComb49]
    simp [linComb_apply, hall]
  apply hc i' copy
  · intro l z hz
    have h := marked z (support l z hz)
    change F l i' (copy z) = F l i z
    unfold F
    rw [nearby_column_linComb49, linComb_apply, linComb_apply]
    apply Finset.sum_congr rfl
    intro s _
    have he : A s i' (copy z) = A s i z := (h s).1
    rw [he]
  · intro l z hz
    have h := marked z (support l z hz)
    have vanish (s) : A s i (copy z) = 0 := (h s).2
    change F l i (copy z) = 0
    unfold F
    rw [nearby_column_linComb49]
    simp [linComb_apply, vanish]

#print axioms nearby_marked_copy_native30
end Q473Plus.Effect.RankTables
