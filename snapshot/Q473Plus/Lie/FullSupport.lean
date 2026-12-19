import Q473Plus.Lie.GeometricTrace
import Q473Plus.Lie.FullStable
namespace Q473Plus.Effect.Swap
open Q473.Main Q473.ModelBridge Q473.Rank Q473.Limit Q473.Variety
open Q473.DepthBridge Q473.PrimeBridge Q473.GroupTheory Q473Plus.Lie.Primes

variable {g d : ℕ} {H : Member g d → Type} [∀ i, AddCommGroup (H i)]
    [∀ i : Member g d, Module.Free ℤ (MemberOrder i)]
    [∀ i : Member g d, Module.Finite ℤ (MemberOrder i)]
    (ρ : ∀ i, MemberOrder i →+* Module.End ℤ (H i))
    (b : ∀ i, H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (i : Member g d)

theorem geometric_full_support {B D : ℕ}
    (comparison : ComplexComparisonAll) (quotients : HasFiniteQuotients)
    (hB : 0 < B)
    (hcorner : ∀ j : ProductEntry (2*(2*g*g)) (d*solvableLineBound (2*g)),
      BoundedCorners (productOrder j) B)
    (splitOrder : ∀ j : Member g d, MemberSplitOrder (chosenHomology comparison)
      (fun a => homologyCoordinates (chosenTorus comparison a).rank) j D) :
    Supported g d (max (B^(2*(2*g*g))) (max D (2*g+1))) := by
  let r := chosenHomology comparison (g := g) (d := d)
  let T := chosenTorus comparison (g := g) (d := d)
  let c := fun j => homologyCoordinates (T j).rank
  let E := torusFamily r T
  intro i p hp x hx hk h hf
  letI : Fact p.Prime := ⟨hp⟩
  let τ := familyRepresentation (fun j => (⊤ : Subgroup (Gal j.K))) E i p (c i)
  have hs := geometric_full_member_stable comparison quotients hB hcorner i p
  obtain ⟨v,hv,hσ⟩ := levelOne_fixed_vector τ
    ((E i p (c i)).coord 1 Nat.zero_lt_one).toAddMonoidHom
    ((E i p (c i)).coord 1 Nat.zero_lt_one).injective
    (familyRepresentation_apply (fun j => (⊤ : Subgroup (Gal j.K))) E i p (c i) 1 Nat.zero_lt_one) x hx hk
  letI : Finite (ModImage τ) := modImage_finite τ
  refine prime_bound_of_trace_model (D := D) _ (modAction τ) hs v hv h ?_
    (fun hD _ => MemberSplitOrder.reduce r c i (splitOrder i) hD)
  intro u hu
  rw [← Subgroup.map_derivedSeries_eq (modProjection_surjective τ) h] at hu
  obtain ⟨σ, hσ', rfl⟩ := hu
  have hm : modAction τ (modProjection τ σ) = (τ σ).val.map PadicInt.toZMod :=
    Matrix.ext fun a b => modAction_apply τ σ a b
  rw [hm]
  exact hσ σ (hf σ.val (Subgroup.map_derivedSeries_le_derivedSeries
    (⊤ : Subgroup (Gal i.K)).subtype h ⟨σ, hσ', rfl⟩))

end Q473Plus.Effect.Swap
