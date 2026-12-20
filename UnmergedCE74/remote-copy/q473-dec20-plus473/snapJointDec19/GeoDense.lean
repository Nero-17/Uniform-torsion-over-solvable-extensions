import TowerPeriod25Dense

namespace Q473Plus.Cad

variable {U H X Y : Type} [Group U] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H]

/-- The same loop realizes a fine sheet and its image on the coarse cover. -/
theorem geoDense_two_levels (γ : U →* H) (dense : DenseRange γ)
    {S T : Subgroup H} (h : S ≤ T)
    (opS : IsOpen (S : Set H)) (opT : IsOpen (T : Set H))
    (ρ : U →* Equiv.Perm X) (τ : U →* Equiv.Perm Y)
    (x : X) (p : X → Y)
    (connX : Function.Surjective (fun u : U => ρ u x))
    (connY : Function.Surjective (fun u : U => τ u (p x)))
    (stabX : ∀ u, ρ u x = x ↔ γ u ∈ S)
    (stabY : ∀ u, τ u (p x) = p x ↔ γ u ∈ T)
    (hp : ∀ u z, p (ρ u z) = τ u (p z)) :
    ∃ (e : (H ⧸ S) ≃ X) (d : (H ⧸ T) ≃ Y),
      e ↑(1 : H) = x ∧ d ↑(1 : H) = p x ∧
      (∀ u : U, ∀ q : H ⧸ S, e (γ u • q) = ρ u (e q)) ∧
      (∀ u : U, ∀ q : H ⧸ T, d (γ u • q) = τ u (d q)) ∧
      (∀ q : H ⧸ S, p (e q) = d (period25_reduce h q)) ∧
      ∀ q : H ⧸ S, ∃ u : U, (↑(γ u) : H ⧸ S) = q ∧
        (↑(γ u) : H ⧸ T) = period25_reduce h q ∧
        e q = ρ u x ∧ d (period25_reduce h q) = τ u (p x) := by
  obtain ⟨e, ex, he⟩ := period25_dense_endpoint γ dense S opS ρ x connX stabX
  obtain ⟨d, dy, hd⟩ := period25_dense_endpoint γ dense T opT τ (p x) connY stabY
  have loops := period25_dense_coset γ dense S opS
  have red := period25_reduction γ h loops ρ τ e d he hd p
    ((congrArg p ex).trans dy.symm) hp
  refine ⟨e, d, ex, dy, he, hd, red, ?_⟩
  intro q
  obtain ⟨u, rfl⟩ := loops q
  have fine := he u ↑(1 : H)
  change e ↑(γ u * 1) = _ at fine
  rw [mul_one, ex] at fine
  refine ⟨u, rfl, rfl, fine, ?_⟩
  exact (red ↑(γ u)).symm.trans ((congrArg p fine).trans (hp u x))

end Q473Plus.Cad
