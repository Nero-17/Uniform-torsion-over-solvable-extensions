import TowerOrbitImage
import TowerPullbackFixed
import TowerCoordinates

namespace Q473Plus.Cad

variable {G P : Type} [Group G] [MulAction G P]

theorem orbit_projection_fields {Ω : Type} [Field Ω] [Algebra ℂ Ω]
    (σ : G →* (Ω ≃ₐ[ℂ] Ω)) (H : Subgroup G) (N : ℕ → Subgroup G)
    {K : ℕ → Type} [∀ n, Field (K n)] [∀ n, Algebra ℂ (K n)]
    {I : ℕ → Type} [∀ n, Fintype (I n)] (y : ∀ n, I n → K n)
    (generate : ∀ n, IntermediateField.adjoin ℂ (Set.range (y n)) = ⊤)
    (vary : ∀ n, ∃ i, y n i ∉ (⊥ : IntermediateField ℂ (K n)))
    (star : ∀ n, {f : P → Quotient (MulAction.orbitRel (↥(H ⊔ N n)) P) //
      Function.Surjective f} → (K n →ₐ[ℂ] Ω))
    (contra : ∀ n (g : G) i, star n
      ⟨_, orbit_translate_surjective _ (orbit_projection_surjective (P := P) (H ⊔ N n)) g⁻¹⟩
        (y n i) = σ g (star n ⟨_, orbit_projection_surjective (H ⊔ N n)⟩ (y n i))) :
    ∀ n, let f := star n ⟨_, orbit_projection_surjective (H ⊔ N n)⟩
         let W := IntermediateField.adjoin ℂ (Set.range (fun i => f (y n i)))
         W.FG ∧ W ≠ ⊥ ∧ ∀ g ∈ H ⊔ N n, ∀ z ∈ W, σ g z = z := by
  classical
  obtain ⟨pull, base, equiv⟩ := orbit_projection_embeddings σ H N y generate star contra
  let f := fun n => star n ⟨_, orbit_projection_surjective (H ⊔ N n)⟩
  have fix (n : ℕ) (g : G) (hg : g ∈ H ⊔ N n) (z : K n) :
      σ g (f n z) = f n z := by
    have e : g • (↑(1 : G) : G ⧸ (H ⊔ N n)) = ↑(1 : G) := by
      change (↑(g * 1) : G ⧸ (H ⊔ N n)) = ↑(1 : G)
      apply QuotientGroup.eq.mpr
      simpa using (H ⊔ N n).inv_mem hg
    have h := equiv n g (↑(1 : G)) z
    rw [e, base] at h
    exact h
  obtain ⟨nonconstant, fixed⟩ := pullback_coordinate_inputs σ H N f
    (fun n g hg => fix n g ((show H ≤ H ⊔ N n from le_sup_left) hg))
    (fun n g hg => fix n g ((show N n ≤ H ⊔ N n from le_sup_right) hg)) y vary
  intro n
  let x := fun i => f n (y n i)
  refine ⟨⟨Finset.univ.image x, by simp [x, f]⟩, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := nonconstant n
    intro he
    apply hi
    rw [← he]
    exact IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)
  · intro g hg
    exact coordinates_fixed x (σ g) (fixed n g hg)

end Q473Plus.Cad
