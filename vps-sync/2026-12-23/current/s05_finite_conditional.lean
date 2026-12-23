import Mathlib

namespace Q473.S05Finite

/-- Take X i to be the embeddings of the field of definition of b i,
with x i the chosen embedding. The joint permutation kernel fixes
all conjugates of these fields. -/
theorem factor_of_basis_descent
    {G M I : Type*} [Group G] [AddCommGroup M] [Module ℤ M] [Finite I]
    (b : Module.Basis I ℤ M) (ρ : G →* (M ≃ₗ[ℤ] M))
    (X : I → Type*) [∀ i, Finite (X i)] (x : ∀ i, X i)
    (σ : ∀ i, G →* Equiv.Perm (X i))
    (h : ∀ i g, σ i g (x i) = x i → ρ g (b i) = b i) :
    ∃ (N : Subgroup G) (_ : N.Normal), Finite (G ⧸ N) ∧
      (∀ g ∈ N, ∀ m : M, ρ g m = m) ∧
      ∃ π : G ⧸ N →* (M ≃ₗ[ℤ] M), ∀ g, π (QuotientGroup.mk g) = ρ g := by
  let τ : G →* (∀ i, Equiv.Perm (X i)) :=
    { toFun := fun g i => σ i g
      map_one' := funext fun i => map_one (σ i)
      map_mul' := fun g k => funext fun i => map_mul (σ i) g k }
  have hk : τ.ker ≤ ρ.ker := by
    intro g hg
    change τ g = 1 at hg
    change ρ g = 1
    have he : (ρ g).toLinearMap = LinearMap.id := by
      apply b.ext
      intro i
      apply h i g
      have hi : σ i g = 1 := congrFun hg i
      rw [hi]
      rfl
    exact LinearEquiv.ext fun m => DFunLike.congr_fun he m
  refine ⟨τ.ker, inferInstance, ?_, ?_, QuotientGroup.lift τ.ker ρ hk, fun _ => rfl⟩
  · exact Finite.of_injective _ (QuotientGroup.quotientKerEquivRange τ).injective
  · intro g hg m
    have he : ρ g = 1 := hk hg
    rw [he]
    rfl

end Q473.S05Finite
