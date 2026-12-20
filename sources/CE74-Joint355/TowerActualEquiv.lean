import TowerEquivariant
import TowerCoordinateDescent

namespace Q473Plus.Cad

/-- The two stabilizers need only fix the affine generators on the distinguished
sheet. Inverse transport on field embeddings realizes precomposition. -/
theorem actual_sheet_embeddings {Ω G : Type} [Field Ω] [Algebra ℂ Ω] [Group G]
    (σ : G →* (Ω ≃ₐ[ℂ] Ω)) (H : Subgroup G) (N : ℕ → Subgroup G)
    {K : ℕ → Type} [∀ n, Field (K n)] [∀ n, Algebra ℂ (K n)]
    (f : ∀ n, K n →ₐ[ℂ] Ω)
    {I : ℕ → Type} (y : ∀ n, I n → K n)
    (generate : ∀ n, IntermediateField.adjoin ℂ (Set.range (y n)) = ⊤)
    (hH : ∀ n g, g ∈ H → ∀ i, σ g (f n (y n i)) = f n (y n i))
    (hN : ∀ n g, g ∈ N n → ∀ i, σ g (f n (y n i)) = f n (y n i)) :
    ∃ pull : ∀ n, (G ⧸ (H ⊔ N n)) → (K n →ₐ[ℂ] Ω),
      (∀ n, pull n (↑(1 : G)) = f n) ∧
      ∀ n (g : G) s z, σ g (pull n s z) = pull n (g • s) z := by
  let S (n : ℕ) : Subgroup G :=
    { carrier := {g | ∀ i, σ g (f n (y n i)) = f n (y n i)}
      one_mem' := by intro i; rw [map_one]; rfl
      mul_mem' := by
        intro a b ha hb i
        rw [map_mul, AlgEquiv.mul_apply, hb i, ha i]
      inv_mem' := by
        intro a ha i
        apply (σ a).injective
        rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, ha i]
        rfl }
  have sub (n : ℕ) : H ⊔ N n ≤ S n :=
    sup_le (fun {g} hg => hH n g hg) (fun {g} hg => hN n g hg)
  refine geometric_sheet_embeddings σ H N (Maps := fun n => K n →ₐ[ℂ] Ω)
    f (fun _ u g => (σ g⁻¹).toAlgHom.comp u) (fun _ u => u) ?_ ?_
  · intro n g z
    change σ (g⁻¹)⁻¹ (f n z) = σ g (f n z)
    rw [inv_inv]
  · intro n g hg
    apply AlgHom.ext
    exact tower_pullback_ext (y n) (generate n) _ _
      (show ∀ i, σ g⁻¹ (f n (y n i)) = f n (y n i) from
        (S n).inv_mem (sub n hg))

end Q473Plus.Cad
