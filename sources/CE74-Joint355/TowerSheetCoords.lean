import TowerActualEquiv

namespace Q473Plus.Cad

/-- On the orbit quotient the two stabilizer conditions follow from the
quotient relation. Only pullback on the generating coordinates is used. -/
theorem orbit_sheet_coordinates {Ω G : Type} [Field Ω] [Algebra ℂ Ω] [Group G]
    (σ : G →* (Ω ≃ₐ[ℂ] Ω)) (H : Subgroup G) (N : ℕ → Subgroup G)
    {K : ℕ → Type} [∀ n, Field (K n)] [∀ n, Algebra ℂ (K n)]
    {I : ℕ → Type} (y : ∀ n, I n → K n)
    (generate : ∀ n, IntermediateField.adjoin ℂ (Set.range (y n)) = ⊤)
    {P : Type} [MulAction G P]
    (Y : ℕ → Type)
    (chart : ∀ n, Quotient (MulAction.orbitRel (↥(H ⊔ N n)) P) → Y n)
    (dominant : ∀ n, (P → Y n) → Prop)
    (hd : ∀ n, dominant n ((fun x : P => chart n (Quotient.mk _ x))))
    (comp : ∀ n f, dominant n f → ∀ g : G, dominant n (fun x => f (g • x)))
    (star : ∀ n, {f : P → Y n // dominant n f} → (K n →ₐ[ℂ] Ω))
    (contra : ∀ n (g : G) i, star n
      ⟨fun x => (fun x : P => chart n (Quotient.mk _ x)) (g⁻¹ • x), comp n _ (hd n) g⁻¹⟩ (y n i) =
      σ g (star n ⟨(fun x : P => chart n (Quotient.mk _ x)), hd n⟩ (y n i))) :
    ∃ pull : ∀ n, (G ⧸ (H ⊔ N n)) → (K n →ₐ[ℂ] Ω),
      (∀ n, pull n (↑(1 : G)) = star n ⟨(fun x : P => chart n (Quotient.mk _ x)), hd n⟩) ∧
      ∀ n (g : G) s z, σ g (pull n s z) = pull n (g • s) z := by
  have fixed (n : ℕ) (g : G) (hg : g ∈ H ⊔ N n) (i : I n) :
      σ g (star n ⟨(fun x : P => chart n (Quotient.mk _ x)), hd n⟩ (y n i)) =
        star n ⟨(fun x : P => chart n (Quotient.mk _ x)), hd n⟩ (y n i) := by
    have eq : (⟨fun x => (fun x : P => chart n (Quotient.mk _ x)) (g⁻¹ • x), comp n _ (hd n) g⁻¹⟩ :
        {f : P → Y n // dominant n f}) = ⟨(fun x : P => chart n (Quotient.mk _ x)), hd n⟩ := by
      apply Subtype.ext
      funext x
      apply congrArg (chart n)
      apply Quotient.sound
      exact ⟨⟨g⁻¹, (H ⊔ N n).inv_mem hg⟩, rfl⟩
    rw [← contra, eq]
  exact actual_sheet_embeddings σ H N (fun n => star n ⟨(fun x : P => chart n (Quotient.mk _ x)), hd n⟩) y generate
    (fun n g hg => fixed n g ((show H ≤ H ⊔ N n from le_sup_left) hg))
    (fun n g hg => fixed n g ((show N n ≤ H ⊔ N n from le_sup_right) hg))

end Q473Plus.Cad

