import TowerPeriodHilbert

namespace Q473Plus.Cad

variable {Ω G : Type} [Field Ω] [Algebra ℂ Ω] [Group G]

/-- A dominant map at the distinguished sheet gives all field embeddings.
The deck transformation on points is inverted before pulling back. -/
theorem geometric_sheet_embeddings
    (σ : G →* (Ω ≃ₐ[ℂ] Ω)) (H : Subgroup G) (N : ℕ → Subgroup G)
    {K : ℕ → Type} [∀ n, Field (K n)] [∀ n, Algebra ℂ (K n)]
    {Maps : ℕ → Type} (base : ∀ n, Maps n)
    (precompose : ∀ n, Maps n → G → Maps n)
    (star : ∀ n, Maps n → (K n →ₐ[ℂ] Ω))
    (contra : ∀ n g z, star n (precompose n (base n) g⁻¹) z =
      σ g (star n (base n) z))
    (stable : ∀ n g, g ∈ H ⊔ N n → precompose n (base n) g = base n) :
    ∃ pull : ∀ n, (G ⧸ (H ⊔ N n)) → (K n →ₐ[ℂ] Ω),
      (∀ n, pull n (↑(1 : G)) = star n (base n)) ∧
      ∀ n (g : G) s z, σ g (pull n s z) = pull n (g • s) z := by
  classical
  have fixed (n : ℕ) (g : G) (hg : g ∈ H ⊔ N n) (z : K n) :
      σ g (star n (base n) z) = star n (base n) z := by
    rw [← contra, stable n g⁻¹ ((H ⊔ N n).inv_mem hg)]
  have rep (n : ℕ) (s : G ⧸ (H ⊔ N n)) : ∃ a : G, (↑a : G ⧸ (H ⊔ N n)) = s := by
    exact Quotient.exists_rep s
  choose a ha using rep
  let pull : ∀ n, (G ⧸ (H ⊔ N n)) → (K n →ₐ[ℂ] Ω) :=
    fun n s => (σ (a n s)).toAlgHom.comp (star n (base n))
  have formula (n : ℕ) (b : G) (z : K n) :
      pull n (↑b) z = σ b (star n (base n) z) := by
    have mem : (a n (↑b))⁻¹ * b ∈ H ⊔ N n := QuotientGroup.eq.mp (ha n (↑b))
    have key := congrArg (σ (a n (↑b))) (fixed n _ mem z)
    rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel_left] at key
    exact key.symm
  refine ⟨pull, ?_, ?_⟩
  · intro n
    ext z
    rw [formula, map_one]
    rfl
  · intro n g s z
    obtain ⟨b, rfl⟩ := Quotient.exists_rep s
    change σ g (pull n (↑b) z) = pull n (↑(g * b)) z
    rw [formula, formula, map_mul, AlgEquiv.mul_apply]

end Q473Plus.Cad
