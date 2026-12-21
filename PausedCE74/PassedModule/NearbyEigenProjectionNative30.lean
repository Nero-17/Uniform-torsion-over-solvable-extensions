import NearbyBasis
import NearbyProjection91
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.Limit Q473.Rank
open CornerTransport Q473Plus.Lie.Nearby Matrix
theorem nearby_eigen_projection_native30 {p m d r n t k : ℕ} [Fact p.Prime]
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
    (D : ℕ → Subgroup (GeneralLinearGroup (Fin n) ℤ_[p])) (sub : ∀ h, D h ≤ U) :
    let A := fun s => matrixAction ρ b (Module.finBasis ℤ R s)
    let j := φ.comp (algebraMap ℤ_[p] O)
    ∃ N : AddSubgroup (Fin r → Fin n → ZMod (p^k)),
      (∀ y, y ∈ N ↔ ∃ a : O, (fun h l =>
        PadicInt.toZModPow (p := p) k (β.equivFun (a * w l) h)) = y) ∧
      ∃ q : ProductEntry (2*m) d,
      ActualQuotient q.variety ρ b (curriedLattice p (nearbyPreimage11 N)) k t ∧
      ∃ c : Fin r → Fin r → Fin (Module.finrank ℤ R) → ℤ_[p],
        let F := columnBlock j (fun a => φ (β a)) (nearbyBlocks12 A c)
        ∀ (i' : Fin n) (copy : Fin n → Fin n),
          (∀ l z, F l i z ≠ 0 → F l i' (copy z) = F l i z) →

          (∀ h v, F h i v ≠ 0 → F h i (copy v) = 0) →
          k ≤ 2 * Nat.log p (candidateBound rankCap m catalog) := by
  intro A j
  obtain ⟨N,mem,hw⟩ := integral_basis_eigenline_stable (n := k) β W W rfl w eigen
  have stable := reduced_tate_stable_of_image_le U W N inc hw
  obtain ⟨q,hq,c,proj⟩ := nearby_projection91 ρ b comparison ss rankCap catalog
    coverage estimate U ht quot φ hp total localUnit β w i hi N mem stable D sub
  refine ⟨N,mem,q,hq,c,?_⟩
  intro F i' copy same cross
  have hd := proj i' copy same cross
  by_contra hlt
  have hstep : 2 * Nat.log p (candidateBound rankCap m catalog) + 1 ≤ k :=
    Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)
  obtain ⟨a,ha⟩ := dvd_trans (pow_dvd_pow (p : V) hstep) hd
  rw [pow_succ, mul_assoc] at ha
  have hc : (p : V) * a = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero (2 * Nat.log p (candidateBound rankCap m catalog)) hp)
    rw [mul_one]
    exact ha.symm
  exact nonunit ⟨⟨(p : V),a,hc,(mul_comm _ _).trans hc⟩,rfl⟩

#print axioms nearby_eigen_projection_native30
end Q473Plus.Effect.RankTables
