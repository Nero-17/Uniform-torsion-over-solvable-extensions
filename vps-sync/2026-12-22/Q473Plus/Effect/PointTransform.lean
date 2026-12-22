import Q473Plus.Effect.NormalizedGraph

namespace Q473Plus.Effect.Atlas.Query
open Q473Plus.Effect.RankTables
variable {Ω : Type} [Field Ω] {r : ℕ}

theorem normalizeProjective_smul_witness (x : Fin r → Ω) (hx : x ≠ 0) :
    ∃ a : Ω, a ≠ 0 ∧ normalizeProjective x hx = a • x := by
  refine ⟨(x (firstProjective x hx))⁻¹, inv_ne_zero (firstProjective_spec x hx).1, ?_⟩
  funext i
  simp [normalizeProjective, div_eq_mul_inv, mul_comm]

theorem normalized_normalizeProjective (x : Fin r → Ω) (hx : x ≠ 0) :
    normalized (normalizeProjective x hx) := by
  obtain ⟨a, ha, e⟩ := normalizeProjective_smul_witness x hx
  rw [e]
  exact ⟨smul_ne_zero ha hx, e.symm.trans (normalizeProjective_scale x hx a ha).symm⟩

theorem normalized_point_cancel (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (x : Fin r → Ω) (hx : normalized x) (h : f x ≠ 0)
    (hn : f.symm (normalizeProjective (f x) h) ≠ 0) :
    normalizeProjective (f.symm (normalizeProjective (f x) h)) hn = x := by
  obtain ⟨hx', ex⟩ := hx
  obtain ⟨a, ha, e⟩ := normalizeProjective_smul_witness (f x) h
  have he : f.symm (normalizeProjective (f x) h) = a • x := by
    rw [e, map_smul, f.symm_apply_apply]
  have aux (y : Fin r → Ω) (hy : y ≠ 0) (ey : y = a • x) :
      normalizeProjective y hy = x := by
    subst y
    exact (normalizeProjective_scale x hx' a ha).trans ex.symm
  exact aux _ hn he

theorem normalized_point_transform
    (P Q : (Fin r → Ω) → Prop) (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (src : ∀ x, P x → ∀ a : Ω, a ≠ 0 → P (a • x))
    (tgt : ∀ x, Q x → ∀ a : Ω, a ≠ 0 → Q (a • x))
    (transport : ∀ y, Q y ↔ P (f.symm y)) :
    ∃ e : {x // normalized x ∧ P x} ≃ {y // normalized y ∧ Q y},
      (∀ x, ∃ h, (e x).val = normalizeProjective (f x.val) h) ∧
      (∀ y, ∃ h, (e.symm y).val = normalizeProjective (f.symm y.val) h) := by
  have hn (g : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) (x : Fin r → Ω)
      (hx : normalized x) : g x ≠ 0 := by
    obtain ⟨h, _⟩ := hx
    simpa using h
  let toPoint : {x // normalized x ∧ P x} → {y // normalized y ∧ Q y} := fun x =>
    ⟨_, normalized_normalizeProjective (f x.val) (hn f _ x.property.1), by
      obtain ⟨a, ha, ea⟩ := normalizeProjective_smul_witness (f x.val) (hn f _ x.property.1)
      rw [ea]
      exact tgt (f x.val) ((transport (f x.val)).mpr (by simpa using x.property.2)) a ha⟩
  let fromPoint : {y // normalized y ∧ Q y} → {x // normalized x ∧ P x} := fun y =>
    ⟨_, normalized_normalizeProjective (f.symm y.val) (hn f.symm _ y.property.1), by
      obtain ⟨a, ha, ea⟩ := normalizeProjective_smul_witness (f.symm y.val) (hn f.symm _ y.property.1)
      rw [ea]
      exact src _ ((transport _).mp y.property.2) a ha⟩
  refine ⟨⟨toPoint, fromPoint, ?_, ?_⟩, fun x => ⟨hn f _ x.property.1, rfl⟩,
    fun y => ⟨hn f.symm _ y.property.1, rfl⟩⟩
  · intro x
    exact Subtype.ext (normalized_point_cancel f x.val x.property.1
      (hn f _ x.property.1) (hn f.symm _ (toPoint x).property.1))
  · intro y
    exact Subtype.ext (normalized_point_cancel f.symm y.val y.property.1
      (hn f.symm _ y.property.1) (hn f _ (fromPoint y).property.1))

end Q473Plus.Effect.Atlas.Query

