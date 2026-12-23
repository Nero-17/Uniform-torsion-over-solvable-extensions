import Mathlib

namespace Q473.CE74.Block2944

variable {K E Ω Γ : Type*} [Field K] [Field E] [Field Ω]
  [Algebra K E] [Algebra K Ω] [Group Γ]

abbrev Emb (K E Ω : Type*) [Field K] [Field E] [Field Ω]
    [Algebra K E] [Algebra K Ω] := E →ₐ[K] Ω

def move (g : Ω ≃ₐ[K] Ω) (i : Emb K E Ω) : Emb K E Ω :=
  g.toAlgHom.comp i

theorem stabilizer (g : Ω ≃ₐ[K] Ω) (i : Emb K E Ω) :
    move g i = i ↔ ∀ x : E, g (i x) = i x :=
  ⟨fun h x => DFunLike.congr_fun h x, fun h => AlgHom.ext h⟩

/-- The image is recorded as the entire permutation and block matrix data. -/
def config (ρ : (Ω ≃ₐ[K] Ω) → Emb K E Ω → Γ) :=
  Set.range (fun g => (move (E := E) g, ρ g))

def projection (S : Set ((Emb K E Ω → Emb K E Ω) × (Emb K E Ω → Γ)))
    (i : Emb K E Ω) : Set Γ :=
  {a | ∃ z ∈ S, z.1 i = i ∧ z.2 i = a}

variable (ρ : (Ω ≃ₐ[K] Ω) → Emb K E Ω → Γ)

theorem block_image (i : Emb K E Ω) :
    projection (config ρ) i = {a | ∃ g : Ω ≃ₐ[K] Ω,
      (∀ x : E, g (i x) = i x) ∧ ρ g i = a} := by
  ext a
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, h, e⟩
    exact ⟨g, (stabilizer g i).mp h, e⟩
  · rintro ⟨g, h, e⟩
    exact ⟨_, ⟨g, rfl⟩, (stabilizer g i).mpr h, e⟩

theorem transport
    (law : ∀ g h i, ρ (g * h) i = ρ g (move h i) * ρ h i)
    (i : Emb K E Ω) (t : Ω ≃ₐ[K] Ω) :
    projection (config ρ) (move t i) =
      (fun a => ρ t i * a * (ρ t i)⁻¹) '' projection (config ρ) i := by
  rw [block_image, block_image]
  apply Set.Subset.antisymm
  · rintro a ⟨g, hg, rfl⟩
    let h := t⁻¹ * g * t
    have hh : ∀ x : E, h (i x) = i x := by
      intro x
      change t.symm (g (t (i x))) = i x
      rw [show g (t (i x)) = t (i x) from hg x, AlgEquiv.symm_apply_apply]
    refine ⟨ρ h i, ⟨h, hh, rfl⟩, ?_⟩
    have e : t * h = g * t := by unfold h; group
    have q := congrArg (fun k => ρ k i) e
    change ρ (t * h) i = ρ (g * t) i at q
    rw [law, law g t, (stabilizer h i).mpr hh] at q
    change ρ t i * ρ h i * (ρ t i)⁻¹ = ρ g (move t i)
    rw [q, mul_inv_cancel_right]
  · rintro a ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    let g := t * h * t⁻¹
    have hg : ∀ x : E, g (move t i x) = move t i x := by
      intro x
      change t (h (t.symm (t (i x)))) = t (i x)
      rw [AlgEquiv.symm_apply_apply, hh]
    refine ⟨g, hg, ?_⟩
    have e : t * h = g * t := by unfold g; group
    have q := congrArg (fun k => ρ k i) e
    change ρ (t * h) i = ρ (g * t) i at q
    rw [law, law g t, (stabilizer h i).mpr hh] at q
    change ρ g (move t i) = ρ t i * ρ h i * (ρ t i)⁻¹
    rw [q, mul_inv_cancel_right]

end Q473.CE74.Block2944