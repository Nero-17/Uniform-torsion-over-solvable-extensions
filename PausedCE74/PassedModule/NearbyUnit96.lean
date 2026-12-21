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
theorem nearby_unit96 {p m d r n t k : ℕ} [Fact p.Prime]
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
    (φ : O →+* V) (hp : (p : V) ≠ 0) (hu : ¬ IsUnit (p : V))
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
        let b₀ := Nat.log p (candidateBound rankCap m catalog)
        (∀ l z a, (p : V)^k ∣ F l a z - F l i z * φ (w a)) ∧
        (∃ y : Fin r × Fin n → ℤ_[p],
          ∑ l, ∑ z, F l i z * j (y (l,z)) = (p : V)^b₀) ∧
        ∃ l z, ¬ (p : V)^(b₀+1) ∣ F l i z := by
  intro A j
  obtain ⟨q,hq,c,_,_,upper,⟨y,lower⟩,_⟩ :=
    nearby_iso67 ρ b comparison ss rankCap catalog coverage estimate U ht quot
      φ hp total localUnit β w i hi N mem stable D sub
  let F := columnBlock j (fun a => φ (β a)) (nearbyBlocks12 A c)
  let b₀ := Nat.log p (candidateBound rankCap m catalog)
  have row : ∑ l, ∑ z, F l i z * j (y (l,z)) = (p : V)^b₀ := by
    simpa only [Finset.sum_apply, Matrix.mulVec, dotProduct, Pi.smul_apply,
      smul_eq_mul, hi, map_one, mul_one] using congrFun lower i
  refine ⟨q,hq,c,?_,⟨y,row⟩,?_⟩
  · intro l z a
    obtain ⟨v,hv⟩ := upper l z
    have h : (p : V)^k ∣ F l i z - v := by
      simpa only [hi,map_one,mul_one] using hv i
    have e : F l a z - F l i z * φ (w a) =
        (F l a z - v * φ (w a)) - (F l i z - v) * φ (w a) := by ring
    change (p : V)^k ∣ F l a z - F l i z * φ (w a)
    rw [e]
    exact dvd_sub (hv a) (dvd_mul_of_dvd_left h _)
  · by_contra! hall
    have h : (p : V)^(b₀+1) ∣ (p : V)^b₀ := by
      rw [← row]
      exact Finset.dvd_sum (fun l _ => Finset.dvd_sum (fun z _ =>
        dvd_mul_of_dvd_left (hall l z) _))
    rw [pow_succ] at h
    obtain ⟨v,hv⟩ := h
    apply hu
    apply isUnit_of_dvd_one
    refine ⟨v, mul_left_cancel₀ (pow_ne_zero b₀ hp) ?_⟩
    rw [mul_one, ← mul_assoc]
    exact hv

#print axioms nearby_unit96
end Q473Plus.Effect.RankTables