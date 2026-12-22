import Q473Plus.Effect.MarkedFrameSlots

namespace Q473Plus.Effect.Atlas.Query
open RankTables Matrix
variable {R k Ω X : Type} [Field k] [Field Ω] [Algebra k Ω]
    {r p s m : ℕ}

theorem lift_graph_transport (c : R → k) (one : R)
    (b : Fin s → Formula (R ⊕ Fin p) (Fin 3 × Fin r))
    (x x₂ : Fin p → Ω) (F : (Matrix (Fin r) (Fin r) Ω)ˣ)
    (mark : Fin m → Fin r → Fin p) (v : X → Fin r → Ω) (S : Set X)
    (B : Fin m → (Matrix (Fin r) (Fin r) Ω)ˣ)
    (hb : ∀ z, holds c (coneQuery one b) (Sum.elim x₂ z) ↔
      holds c (coneQuery one b) (Sum.elim x (Function.uncurry (inFrame (frameEquiv F) z))))
    (scale : ∀ (u w z : Fin r → Ω) (a : Ω), a ≠ 0 →
      (holds c (coneQuery one b) (Sum.elim x (triple u (a • w) z)) ↔
       holds c (coneQuery one b) (Sum.elim x (triple u w z))))
    (moved : ∀ i, ∃ h, x₂ ∘ mark i = normalizeProjective (frameEquiv F (x ∘ mark i)) h)
    (lift : ∀ i y, y ∈ S → ∀ u : Fin r → Ω, u ≠ 0 →
      (holds c (coneQuery one b) (Sum.elim x (triple (v y) (x ∘ mark i) u)) ↔
        ∃ a : Ω, u = a • ((B i).val *ᵥ v y))) :
    ∀ i y, y ∈ S → ∀ u : Fin r → Ω, u ≠ 0 →
      (holds c (coneQuery one b)
        (Sum.elim x₂ (triple (frameEquiv F (v y)) (x₂ ∘ mark i) u)) ↔
        ∃ a : Ω, u = a • ((F * B i * F⁻¹).val *ᵥ frameEquiv F (v y))) := by
  let f := frameEquiv F
  have pull (u w z : Fin r → Ω) :
      Function.uncurry (inFrame f (triple (f u) (f w) (f z))) = triple u w z := by
    funext ⟨i,j⟩
    fin_cases i
    · change f.symm (f u) j = u j
      rw [f.symm_apply_apply]
    · change f.symm (f w) j = w j
      rw [f.symm_apply_apply]
    · change f.symm (f z) j = z j
      rw [f.symm_apply_apply]
  intro i y hy u hu
  obtain ⟨z, rfl⟩ := f.surjective u
  obtain ⟨hn, hm⟩ := moved i
  obtain ⟨a, ha, ea⟩ := normalizeProjective_smul_witness _ hn
  have mark_eq : x₂ ∘ mark i = f (a • (x ∘ mark i)) := by
    rw [map_smul]
    exact hm.trans ea
  have comm : (F * B i * F⁻¹).val *ᵥ f (v y) = f ((B i).val *ᵥ v y) := by
    change (F.val * (B i).val * (F⁻¹).val) *ᵥ (F.val *ᵥ v y) =
      F.val *ᵥ ((B i).val *ᵥ v y)
    rw [Matrix.mulVec_mulVec, mul_assoc, show (F⁻¹).val * F.val = 1 from F.inv_val, mul_one, Matrix.mulVec_mulVec]
  have hz : z ≠ 0 := by
    intro h
    exact hu (by rw [h, map_zero])
  rw [mark_eq, hb, pull, scale _ _ _ _ ha, lift i y hy z hz, comm]
  apply exists_congr
  intro t
  rw [← map_smul, f.injective.eq_iff]

end Q473Plus.Effect.Atlas.Query


