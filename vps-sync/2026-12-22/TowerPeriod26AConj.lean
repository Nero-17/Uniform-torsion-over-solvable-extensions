import TowerPeriod25BlockJoin

namespace Q473Plus.Cad

/-- A finite list of configuration representatives works for the actual
stabilizer representations, with independently chosen marked stalks. -/
theorem period26_stabilizer_representatives
    {G Γ I X : Type} [Group G] [Group Γ] [MulAction G I]
    {K : X → Type} [∀ x, Group (K x)] [∀ x, MulAction (K x) I]
    (c : G → I → Γ)
    (mul : ∀ g h i, c (g * h) i = c g (h • i) * c h i)
    (ρ : ∀ x, K x →* G) (i : X → I)
    (act : ∀ x (a : K x) (u : I), ρ x a • u = a • u)
    (trans : ∀ x (u v : I), ∃ b : K x, b • u = v)
    (σ : ∀ x, MulAction.stabilizer (K x) (i x) →* Γ)
    (block : ∀ x (a : MulAction.stabilizer (K x) (i x)),
      σ x a = c (ρ x a) (i x))
    (finite : ∃ s : Set X, s.Finite ∧ ∀ x, ∃ y ∈ s, ∃ g : G,
      (fun z => g * z * g⁻¹) '' Set.range (ρ x) = Set.range (ρ y)) :
    ∃ s : Set X, s.Finite ∧ ∀ x, ∃ y ∈ s, ∃ γ : Γ,
      (fun z => γ * z * γ⁻¹) '' Set.range (σ x) = Set.range (σ y) := by
  have stalk (x : X) : Set.range (σ x) = residueStalkImage c (ρ x) (i x) := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, (act x a (i x)).trans a.property, (block x a).symm⟩
    · rintro ⟨a, ha, rfl⟩
      let b : MulAction.stabilizer (K x) (i x) := ⟨a, (act x a (i x)).symm.trans ha⟩
      exact ⟨b, block x b⟩
  obtain ⟨s, hs, cover⟩ := finite
  refine ⟨s, hs, ?_⟩
  intro x
  obtain ⟨y, hy, g, hg⟩ := cover x
  have conj : ∀ z, z ∈ (ρ y).range ↔ ∃ w ∈ (ρ x).range, z = g * w * g⁻¹ := by
    intro z
    change z ∈ Set.range (ρ y) ↔ ∃ w ∈ Set.range (ρ x), z = g * w * g⁻¹
    rw [← hg]
    constructor
    · rintro ⟨w, hw, he⟩
      exact ⟨w, hw, he.symm⟩
    · rintro ⟨w, hw, he⟩
      exact ⟨w, hw, he.symm⟩
  have move : ∀ u v : I, ∃ b : K y, ρ y b • u = v := by
    intro u v
    obtain ⟨b, hb⟩ := trans y u v
    exact ⟨b, (act y b u).trans hb⟩
  obtain ⟨γ, hγ⟩ := residueStalk_conjugacy c mul (ρ x) (ρ y) (i x) (i y) g conj move
  exact ⟨y, hy, γ, by rw [stalk x, stalk y, hγ]⟩

end Q473Plus.Cad
