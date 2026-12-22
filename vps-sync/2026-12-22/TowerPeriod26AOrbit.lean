import TowerPeriod25BlockJoin

namespace Q473Plus.Cad

variable {G Γ I K L : Type} [Group G] [Group Γ] [MulAction G I]
  [Group K] [Group L] [MulAction K I] [MulAction L I]
  (c : G → I → Γ)
  (mul : ∀ g h i, c (g * h) i = c g (h • i) * c h i)
  (ρ : K →* G) (act : ∀ (a : K) (u : I), ρ a • u = a • u)
  (i : I)

include mul act in
def orbitStalkHom : MulAction.stabilizer K i →* Γ where
  toFun a := c (ρ a) i
  map_one' := by
    change c (ρ 1) i = 1
    rw [map_one]
    have e := mul 1 1 i
    rw [one_mul, one_smul] at e
    exact mul_left_cancel (e.symm.trans (mul_one _).symm)
  map_mul' a b := by
    change c (ρ ((a : K) * (b : K))) i = c (ρ a) i * c (ρ b) i
    have h : (b : K) • i = i := b.property
    rw [map_mul, mul, act, h]

theorem orbitStalkHom_range :
    ((orbitStalkHom c mul ρ act i).range : Set Γ) = residueStalkImage c ρ i := by
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, (act a i).trans a.property, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, (act a i).symm.trans ha⟩, rfl⟩

theorem orbitStalkHom_conjugacy
    (τ : L →* G) (act' : ∀ (a : L) (u : I), τ a • u = a • u)
    (j : I) (trans : ∀ u v : I, ∃ b : L, b • u = v)
    (g : G) (conj : ∀ x, x ∈ τ.range ↔ ∃ y ∈ ρ.range, x = g * y * g⁻¹) :
    ∃ γ : Γ, ((orbitStalkHom c mul τ act' j).range : Set Γ) =
      (fun z => γ * z * γ⁻¹) '' ((orbitStalkHom c mul ρ act i).range : Set Γ) := by
  rw [orbitStalkHom_range, orbitStalkHom_range]
  apply residueStalk_conjugacy c mul ρ τ i j g conj
  intro u v
  obtain ⟨b, hb⟩ := trans u v
  exact ⟨b, (act' b u).trans hb⟩

end Q473Plus.Cad
