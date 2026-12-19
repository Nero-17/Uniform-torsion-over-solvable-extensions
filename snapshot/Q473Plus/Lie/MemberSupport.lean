import Q473Plus.Lie.TracePrime
import Q473.PrimeBridge.FromLevels
import Q473.DepthBridge.ActualFamily
import Q473.DepthBridge.Both
namespace Q473Plus.Lie.Primes
open Q473.Main Q473.ModelBridge Q473.Rank Q473.Limit Q473.Variety
open Q473.DepthBridge Q473.PrimeBridge Q473.GroupTheory

variable {g d B : ℕ} {H : Member g d → Type} [∀ i, AddCommGroup (H i)]
  [∀ i, Module.Free ℤ (H i)] [∀ i, Module.Finite ℤ (H i)]
  [∀ i : Member g d, Module.Free ℤ (MemberOrder i)]
  [∀ i : Member g d, Module.Finite ℤ (MemberOrder i)]
  (ρ : ∀ i : Member g d, MemberOrder i →+* Module.End ℤ (H i))
  (τ : ∀ (i : Member g d) (p : ℕ) [Fact p.Prime],
    (H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) →
      memberEndGroup i →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
  (b : ∀ i, H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))

theorem member_stable
    (faithful : ∀ i, Function.Injective (ρ i))
    (rank : ∀ i, Module.finrank ℤ (H i) = 2 * g)
    (hτ : ∀ i (p : ℕ) [Fact p.Prime] c, Continuous (τ i p c))
    (hq : IndividualQuotients ρ τ) (hB : 0 < B)
    (hcorner : ∀ j : ProductEntry (2*(2*g*g)) (d*(3^((2*g)^4)*solvableLineBound (2*g))),
      BoundedCorners (productOrder j) B)
    (i : Member g d) (p : ℕ) [Fact p.Prime] :
    StableQuotients (S := fun _ : Unit => Fin (Module.finrank ℤ (MemberOrder i)))
      (fun _ => basisMatrices ρ b i) (B^(2*(2*g*g))) (modAction (τ i p (b i))) := by
  let J := ProductEntry (2*(2*g*g)) (d*(3^((2*g)^4)*solvableLineBound (2*g)))
  apply stableQuotients_of_corners ρ b (fun j : J => productOrder j)
    (fun _ : Unit => i) i () (b i) _ hB hcorner
  · apply stableCorners_of_open ρ (fun j : J => productOrder j) i (b i)
      (τ i p (b i)) (hτ i p (b i))
    intro V ho hpos hindex r hr hr'
    intro W hW
    obtain ⟨F, hF, hdeg, hfix, hends⟩ :=
      member_relative_field i (ρ i) (faithful i) (rank i) V ho hindex
    letI : FiniteDimensional i.K F := hF
    letI : NumberField F := NumberField.of_module_finite i.K F
    obtain ⟨A, hA, hqA⟩ := hq i p (b i) V ho hpos F hF hfix hends r hr 1
      Nat.zero_lt_one (firstLevel W) (exists_firstLevelKernel W) hW
    let j : J := {
      K := ↥F
      variety := A
      dimension := hA.trans_le (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right g hr'))
      degree := hdeg }
    exact ⟨j, hqA.toTateQuotient.toCornerQuotient⟩
  · intro x
    obtain ⟨z, hz⟩ := finBasis_generates (MemberOrder i) x
    exact ⟨z, linComb_of_integral_coefficients ℤ_[p] (matrixAction (ρ i) (b i))
      (Module.finBasis ℤ (MemberOrder i)) x z hz⟩


theorem member_supported {D : ℕ}
    (E : ∀ (i : Member g d) (p : ℕ) [Fact p.Prime],
      (H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) → LayerCoordinates p (Fin (2*g)) i.variety.Points)
    (faithful : ∀ i, Function.Injective (ρ i))
    (rank : ∀ i, Module.finrank ℤ (H i) = 2 * g)
    (hq : IndividualQuotients ρ (familyRepresentation memberEndGroup E)) (hB : 0 < B)
    (hcorner : ∀ j : ProductEntry (2*(2*g*g)) (d*(3^((2*g)^4)*solvableLineBound (2*g))),
      BoundedCorners (productOrder j) B)
    (models : ∀ i (p : ℕ) [Fact p.Prime], D < p →
      ∀ L : IntermediateField (ZMod p) (AlgebraicClosure (ZMod p)),
      TraceModel (basisMatrices ρ b i) g L) :
    Supported g d (max (B^(2*(2*g*g))) (max D (2*g+1))) := by
  intro i p hp x hx hk h hf
  letI : Fact p.Prime := ⟨hp⟩
  let T := familyRepresentation memberEndGroup E i p (b i)
  have hs := member_stable ρ (familyRepresentation memberEndGroup E) b faithful rank
    (familyRepresentation_continuous memberEndGroup E) hq hB hcorner i p
  obtain ⟨v,hv,hσ⟩ := levelOne_fixed_vector T
    ((E i p (b i)).coord 1 Nat.zero_lt_one).toAddMonoidHom
    ((E i p (b i)).coord 1 Nat.zero_lt_one).injective
    (familyRepresentation_apply memberEndGroup E i p (b i) 1 Nat.zero_lt_one) x hx hk
  letI : Finite (ModImage T) := modImage_finite T
  refine prime_bound_of_trace_model (D := D) _ (modAction T) hs v hv h ?_
    (fun hD _ => models i p hD)
  intro u hu
  rw [← Subgroup.map_derivedSeries_eq (modProjection_surjective T) h] at hu
  obtain ⟨σ, hσ', rfl⟩ := hu
  have hm : modAction T (modProjection T σ) = (T σ).val.map PadicInt.toZMod :=
    Matrix.ext fun a b => modAction_apply T σ a b
  rw [hm]
  exact hσ σ (hf σ.val (Subgroup.map_derivedSeries_le_derivedSeries
    (memberEndGroup i).subtype h ⟨σ, hσ', rfl⟩))

end Q473Plus.Lie.Primes
