import TowerCad20Arithmetic

namespace Q473Plus.Cad

variable {G Γ I K L : Type} [Group G] [Group Γ] [MulAction G I]
  [Group K] [Group L]

/-- The image on the chosen stalk of the subgroup fixing its embedding. -/
def residueStalkImage (c : G → I → Γ) (ρ : K →* G) (i : I) : Set Γ :=
  {z | ∃ σ : K, ρ σ • i = i ∧ c (ρ σ) i = z}

theorem residueStalk_transport (c : G → I → Γ)
    (mul : ∀ g h i, c (g * h) i = c g (h • i) * c h i)
    (ρ : K →* G) (τ : L →* G) (i : I) (g : G)
    (transport : ∀ a, ∃ b, τ b * g = g * ρ a)
    (reverse : ∀ b, ∃ a, τ b * g = g * ρ a) :
    residueStalkImage c τ (g • i) =
      (fun z => c g i * z * (c g i)⁻¹) '' residueStalkImage c ρ i := by
  have fix (a : K) (b : L) (e : τ b * g = g * ρ a) :
      τ b • (g • i) = g • i ↔ ρ a • i = i := by
    rw [← mul_smul, e, mul_smul]
    exact (MulAction.injective g).eq_iff
  have val (a : K) (b : L) (e : τ b * g = g * ρ a) (ha : ρ a • i = i) :
      c g i * c (ρ a) i * (c g i)⁻¹ = c (τ b) (g • i) := by
    have h := congrArg (fun t => c t i) e
    change c (τ b * g) i = c (g * ρ a) i at h
    rw [mul, mul, ha] at h
    rw [← h, mul_inv_cancel_right]
  ext z
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, e⟩ := reverse b
    have ha := (fix a b e).mp hb
    exact ⟨_, ⟨a, ha, rfl⟩, val a b e ha⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    obtain ⟨b, e⟩ := transport a
    exact ⟨b, (fix a b e).mpr ha, (val a b e ha).symm⟩

theorem residueStalk_conjugacy (c : G → I → Γ)
    (mul : ∀ g h i, c (g * h) i = c g (h • i) * c h i)
    (ρ : K →* G) (τ : L →* G) (i j : I) (g : G)
    (conj : ∀ x, x ∈ τ.range ↔ ∃ y ∈ ρ.range, x = g * y * g⁻¹)
    (trans : ∀ u v : I, ∃ b : L, τ b • u = v) :
    ∃ γ : Γ, residueStalkImage c τ j =
      (fun z => γ * z * γ⁻¹) '' residueStalkImage c ρ i := by
  obtain ⟨t, ht⟩ := trans (g • i) j
  have hj : (τ t * g) • i = j := by rw [mul_smul, ht]
  refine ⟨c (τ t * g) i, ?_⟩
  rw [← hj]
  apply residueStalk_transport c mul ρ τ i (τ t * g)
  · intro a
    obtain ⟨b, hb⟩ := (conj _).mpr ⟨ρ a, ⟨a, rfl⟩, rfl⟩
    refine ⟨t * b * t⁻¹, ?_⟩
    rw [map_mul, map_mul, map_inv, hb]
    group
  · intro b
    obtain ⟨_, ⟨a, rfl⟩, he⟩ :=
      (conj (τ (t⁻¹ * b * t))).mp ⟨_, rfl⟩
    rw [map_mul, map_mul, map_inv] at he
    refine ⟨a, ?_⟩
    calc
      _ = τ t * (τ t⁻¹ * τ b * τ t) * g := by rw [map_inv]; group
      _ = _ := by rw [map_inv, he]; group

end Q473Plus.Cad
