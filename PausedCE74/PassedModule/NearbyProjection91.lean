import NearbyMinor90
import NearbyIso67
import MinorDepth69
import BettiQuotient07
import NearbySand52
import Q473.Limit.IsogenyInput
import Q473Plus.Effect.CatalogCorners
import Q473Plus.Lie.CurriedLattice
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.Limit Q473.Rank
open CornerTransport Q473Plus.Lie.Nearby Matrix
theorem nearby_projection91 {p m d r n t k : ℕ} [Fact p.Prime]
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
    (N : AddSubgroup (Fin r → Fin n → ZMod (p^k)))
    (mem : ∀ y, y ∈ N ↔ ∃ a : O, (fun j l =>
      PadicInt.toZModPow (p := p) k (β.equivFun (a * w l) j)) = y)
    (stable : ∀ u ∈ U, ∀ y ∈ N,
      (fun a => u.val.map (PadicInt.toZModPow (p := p) k) *ᵥ y a) ∈ N)
    (D : ℕ → Subgroup (GeneralLinearGroup (Fin n) ℤ_[p])) (sub : ∀ h, D h ≤ U) :
    let A := fun s => matrixAction ρ b (Module.finBasis ℤ R s)
    let j := φ.comp (algebraMap ℤ_[p] O)
    ∃ q : ProductEntry (2*m) d,
      ActualQuotient q.variety ρ b (curriedLattice p (nearbyPreimage11 N)) k t ∧
      ∃ c : Fin r → Fin r → Fin (Module.finrank ℤ R) → ℤ_[p],
        let F := columnBlock j (fun a => φ (β a)) (nearbyBlocks12 A c)
        ∀ (i' : Fin n) (copy : Fin n → Fin n),
          (∀ l z, F l i z ≠ 0 → F l i' (copy z) = F l i z) →

          (∀ h v, F h i v ≠ 0 → F h i (copy v) = 0) →
          (p : V)^k ∣ (p : V)^(2 * Nat.log p (candidateBound rankCap m catalog)) := by
  intro A j
  obtain ⟨q,hq,c,minor,⟨y,row⟩,_⟩ :=
    nearby_minor90 ρ b comparison ss rankCap catalog coverage estimate U ht quot
      φ hp total localUnit β w i hi N mem stable D sub
  let F := columnBlock j (fun a => φ (β a)) (nearbyBlocks12 A c)
  refine ⟨q,hq,c,?_⟩
  dsimp only
  intro i' copy same cross
  have mixed (l : Fin r) (z : Fin n) (h : Fin r) (v : Fin n) :
      (p : V)^k ∣ F l i z * F h i v := by
    by_cases hv : F h i v = 0
    · rw [hv, mul_zero]; exact dvd_zero _
    have hm : (p : V)^k ∣ F l i z * F h i' (copy v) - F h i (copy v) * F l i' z :=
      minor i i' l z h (copy v)
    have hs : F h i' (copy v) = F h i v := same h v hv
    have hc : F h i (copy v) = 0 := cross h v hv
    rw [hs, hc, zero_mul, sub_zero] at hm
    exact hm
  rw [two_mul, pow_add, ← row]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.dvd_sum fun l _ => Finset.dvd_sum fun z _ =>
    Finset.dvd_sum fun h _ => Finset.dvd_sum fun v _ => ?_
  rw [mul_mul_mul_comm]
  exact dvd_mul_of_dvd_left (mixed h v l z) (j (y (h,v)) * j (y (l,z)))

end Q473Plus.Effect.RankTables

