import NearbyIntegralBlocksNative32
import Q473Plus.Lie.PrincipalProduct

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.Limit Q473.Rank
open Q473.PrimeBridge Q473.GroupTheory Q473Plus.Lie.Primes
open CornerTransport Q473Plus.Lie.Nearby Q473Plus.Lie.Grid.Model Matrix

theorem nearby_principal_product_native35 {p g d r k : ℕ} [Fact p.Prime]
    {H : Member g d → Type} [∀ I, AddCommGroup (H I)]
    (ρ : ∀ I : Member g d, MemberOrder I →+* Module.End ℤ (H I))
    (T : ∀ I, TorusAction I (ρ I))
    (integral : IntegralComparison) (quotients : HasFiniteQuotients)
    (I : Member g d) (b : H I ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (hr : 0 < r) (hr' : r ≤ 2*g) (hk : 0 < k)
    (comparison : ComplexComparisonAll) (ss : GroundSemisimplicity)
    (rankCap : ℕ) (catalog : (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ j : ProductEntry (2*(2*g^2)) (d*p^(2*(2*g)^2)), ∃ u ≤ rankCap,
      ∃ E : Coordinates (1 : productOrder j) u, regularCoefficients E ∈ catalog u)
    (estimate : ∀ u ≤ rankCap, ∀ s, EuclideanVolumeEstimate u s)
    {O V : Type} [CommRing O] [Algebra ℤ_[p] O] [CommRing V] [IsDomain V]
    (φ : O →+* V) (hp : (p : V) ≠ 0)
    (total : ∀ a b : O, a ∣ b ∨ b ∣ a)
    (localUnit : ∀ a : O, IsUnit (φ a) → IsUnit a)
    (β : Module.Basis (Fin r) ℤ_[p] O)
    (w : Fin (2*g) → O) (i : Fin (2*g)) (hi : w i = 1)
    (W : Subgroup (GeneralLinearGroup (Fin (2*g)) ℤ_[p]))
    (inc : (principalTwo p (2*g) (LayerCoordinates.representation (Gal I.K) (torusFamily ρ T I p b)).range).map (Units.map ((PadicInt.toZModPow (p := p) k).mapMatrix
      (m := Fin (2*g))).toMonoidHom) ≤ W.map (Units.map
        ((PadicInt.toZModPow (p := p) k).mapMatrix (m := Fin (2*g))).toMonoidHom))
    (eigen : ∀ u ∈ W, ∃ z : O, u.val.map (algebraMap ℤ_[p] O) *ᵥ w = z • w)
    (D : ℕ → Subgroup (GeneralLinearGroup (Fin (2*g)) ℤ_[p])) (sub : ∀ h, D h ≤ (principalTwo p (2*g) (LayerCoordinates.representation (Gal I.K) (torusFamily ρ T I p b)).range))
    {B : Type} (μ D₀ : B → ℕ)
    (e : (Σ l, Fin (μ l) × Fin (D₀ l)) ≃ Fin (2*g))
    (l : B) (a a' : Fin (μ l)) (u : Fin (D₀ l)) (different : a ≠ a')
    (row : i = e ⟨l,a,u⟩)
    (off : ∀ s q, l ≠ q → ∀ h v,
      matrixAction (ρ I) b (Module.finBasis ℤ (MemberOrder I) s) i (e ⟨q,h,v⟩) = 0)
    (cross : ∀ s h, a ≠ h → ∀ v,
      matrixAction (ρ I) b (Module.finBasis ℤ (MemberOrder I) s) i (e ⟨l,h,v⟩) = 0)
    (same : ∀ s v, matrixAction (ρ I) b (Module.finBasis ℤ (MemberOrder I) s)
      (e ⟨l,a',u⟩) (e ⟨l,a',v⟩) =
      matrixAction (ρ I) b (Module.finBasis ℤ (MemberOrder I) s) (e ⟨l,a,u⟩) (e ⟨l,a,v⟩)) :
    k ≤ 2 * Nat.log p (candidateBound rankCap (2*g^2) catalog) := by
  have ht : r*g ≤ 2*g^2 := by
    rw [pow_two, ← mul_assoc]
    exact Nat.mul_le_mul_right g hr'
  refine nearby_integral_blocks_native32 (k := k) (r := r) (ρ I) b comparison ss
    rankCap catalog coverage estimate
    (principalTwo p (2*g) (LayerCoordinates.representation (Gal I.K) (torusFamily ρ T I p b)).range)
    ht ?_ φ hp total localUnit β w i hi W inc eigen D sub μ D₀ e l a a' u different row off cross same
  letI := padicBlockAction p (Fin (2*g)) (GeneralLinearGroup (Fin (2*g)) ℤ_[p]) r
  intro L stable
  exact principalTwo_actual ρ T integral quotients I p b r hr hr' k hk
    {x | padicReduction p (Fin r × Fin (2*g)) k x ∈ L}
    ⟨L,fun _ => Iff.rfl⟩ (fun z hz x hx => stable z hz x hx)

#print axioms nearby_principal_product_native35
end Q473Plus.Effect.RankTables
