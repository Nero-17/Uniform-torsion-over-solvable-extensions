import TowerPeriod26VFactor

namespace Q473Plus.Cad

/-- Choose the pointed identifications once for the whole tower. Every pointed
transition commuting with loops then agrees with reduction on the same sheets. -/
theorem period_tower_pointed_join {U V H : Type} [Group U] [Group V] [Group H]
    (π : U →* V) (onto : Function.Surjective π) (γ : U →* H)
    (S : ℕ → Subgroup H) (X : ℕ → Type)
    (ρ : ∀ j, U →* Equiv.Perm (X j)) (x : ∀ j, X j)
    (loops : ∀ j, Function.Surjective (fun u : U => (↑(γ u) : H ⧸ S j)))
    (connected : ∀ j, Function.Surjective (fun u : U => ρ j u (x j)))
    (stab : ∀ j u, ρ j u (x j) = x j ↔ γ u ∈ S j)
    (triv : ∀ j, ∀ u ∈ π.ker, ∀ y, ρ j u y = y) :
    ∃ σ : ∀ j, V →* Equiv.Perm (X j), ∃ e : ∀ j, (H ⧸ S j) ≃ X j,
      (∀ j u, σ j (π u) = ρ j u) ∧ (∀ j, e j (↑(1 : H)) = x j) ∧
      (∀ j u q, e j (γ u • q) = σ j (π u) (e j q)) ∧
      ∀ j k (r : (H ⧸ S j) → H ⧸ S k) (f : X j → X k),
        (∀ u, r (↑(γ u)) = ↑(γ u)) → f (x j) = x k →
        (∀ u y, f (ρ j u y) = ρ k u (f y)) →
        (∀ q, f (e j q) = e k (r q)) ∧
        ∀ v y, f (σ j v y) = σ k v (f y) := by
  choose σ e h using fun j => period26_vfactor π onto γ (S j) (ρ j) (x j)
    (loops j) (connected j) (stab j) (triv j)
  refine ⟨σ, e, fun j => (h j).1, fun j => (h j).2.1, fun j => (h j).2.2, ?_⟩
  intro j k r f hr hf equiv
  have endpoint (i : ℕ) (u : U) : e i (↑(γ u)) = ρ i u (x i) := by
    have a := (h i).2.2 u (↑(1 : H))
    change e i (↑(γ u * 1)) = σ i (π u) (e i (↑(1 : H))) at a
    rw [mul_one, (h i).1 u, (h i).2.1] at a
    exact a
  constructor
  · intro q
    obtain ⟨u, rfl⟩ := loops j q
    rw [hr u, endpoint j u, endpoint k u, equiv, hf]
  · intro v y
    obtain ⟨u, rfl⟩ := onto v
    rw [(h j).1 u, (h k).1 u, equiv]

end Q473Plus.Cad
