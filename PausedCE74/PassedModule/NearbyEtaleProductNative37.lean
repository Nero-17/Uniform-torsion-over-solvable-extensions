import Q473.Division.FiniteQuotientComplete
import Q473.DepthBridge.QuotientDimension
import NearbyPrincipalProductNative35
import Q473Plus.Effect.ActualSandwich
import Q473Plus.Lie.ActualFrame
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.Limit Q473.Rank
open Q473.PrimeBridge Q473.GroupTheory Q473Plus.Lie.Primes
open CornerTransport Q473Plus.Lie.Nearby Q473Plus.Lie.Grid.Model Matrix

open Q473.Fields Q473.Division Q473Plus.Lie
theorem nearby_etale_product_native37 {p g d r k : ℕ} [Fact p.Prime]
    {H : Member g d → Type} [∀ I, AddCommGroup (H I)]
    (ρ : ∀ I : Member g d, MemberOrder I →+* Module.End ℤ (H I))
    (T : ∀ I, TorusAction I (ρ I))
    (quotients : FiniteEtaleQuotients)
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
    {B : Type} (μ D₀ : B → ℕ)
    (e : (Σ l, Fin (μ l) × Fin (D₀ l)) ≃ Fin (2*g))
    (l : B) (a a' : Fin (μ l)) (u : Fin (D₀ l)) (different : a ≠ a')
    (row : i = e ⟨l,a,u⟩)
    (off : ∀ s q, l ≠ q → ∀ h v,
      matrixAction (ρ I) b (memberBasisNative37 (I := I) (ρ I) (T I) b s) i (e ⟨q,h,v⟩) = 0)
    (cross : ∀ s h, a ≠ h → ∀ v,
      matrixAction (ρ I) b (memberBasisNative37 (I := I) (ρ I) (T I) b s) i (e ⟨l,h,v⟩) = 0)
    (same : ∀ s v, matrixAction (ρ I) b (memberBasisNative37 (I := I) (ρ I) (T I) b s)
      (e ⟨l,a',u⟩) (e ⟨l,a',v⟩) =
      matrixAction (ρ I) b (memberBasisNative37 (I := I) (ρ I) (T I) b s) (e ⟨l,a,u⟩) (e ⟨l,a,v⟩)) :
    ¬ 2 * Nat.log p (candidateBound rankCap (2*g^2) catalog) < k := by
  let integral : IntegralComparison := comparison.integral
  apply Nat.not_lt.mpr
  exact nearby_principal_product_native35 ρ T integral
    (finite_quotients_of_comparison (quotients_of_finite_etale quotients)
      (fun A => integral.complex A)) I b hr hr' hk comparison ss rankCap catalog
    coverage estimate φ hp total localUnit β w i hi W inc eigen
    (fun _ => principalTwo p (2*g)
      (LayerCoordinates.representation (Gal I.K) (torusFamily ρ T I p b)).range)
    (fun _ => le_rfl) μ D₀ e l a a' u different row off cross same

#print axioms nearby_etale_product_native37
end Q473Plus.Effect.RankTables
