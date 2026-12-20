import TowerEquivariant

namespace Q473Plus.Cad

theorem quotient_sheet_embeddings {Ω G : Type} [Field Ω] [Algebra ℂ Ω] [Group G]
    (σ : G →* (Ω ≃ₐ[ℂ] Ω)) (H : Subgroup G) (N : ℕ → Subgroup G)
    {K : ℕ → Type} [∀ n, Field (K n)] [∀ n, Algebra ℂ (K n)]
    {P : Type} [MulAction G P] {Y : ℕ → Type}
    (project : ∀ n, P → Y n)
    (factor : ∀ n (x : P), ∃ f : G ⧸ (H ⊔ N n) → Y n,
      ∀ g : G, project n (g⁻¹ • x) = f (↑g))
    (dominant : ∀ n, (P → Y n) → Prop)
    (hd : ∀ n, dominant n (project n))
    (comp : ∀ n f, dominant n f → ∀ g : G, dominant n (fun x => f (g • x)))
    (star : ∀ n, {f : P → Y n // dominant n f} → (K n →ₐ[ℂ] Ω))
    (contra : ∀ n (g : G) z, star n
      ⟨fun x => project n (g⁻¹ • x), comp n _ (hd n) g⁻¹⟩ z =
      σ g (star n ⟨project n, hd n⟩ z)) :
    ∃ pull : ∀ n, (G ⧸ (H ⊔ N n)) → (K n →ₐ[ℂ] Ω),
      (∀ n, pull n (↑(1 : G)) = star n ⟨project n, hd n⟩) ∧
      ∀ n (g : G) s z, σ g (pull n s z) = pull n (g • s) z := by
  refine geometric_sheet_embeddings σ H N
    (Maps := fun n => {f : P → Y n // dominant n f})
    (fun n => ⟨project n, hd n⟩)
    (fun n f g => ⟨fun x => f.val (g • x), comp n _ f.property g⟩) star contra ?_
  intro n g hg
  apply Subtype.ext
  funext x
  obtain ⟨f, hf⟩ := factor n x
  have e : (↑(1 : G) : G ⧸ (H ⊔ N n)) = ↑g⁻¹ := by
    apply QuotientGroup.eq.mpr
    simpa using (H ⊔ N n).inv_mem hg
  change project n (g • x) = project n x
  simpa using (hf g⁻¹).trans ((congrArg f e.symm).trans (hf 1).symm)

end Q473Plus.Cad
