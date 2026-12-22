import Q473Plus.Effect.HilbertOrbit
namespace Q473Plus.Effect.Atlas.Query
open RankTables
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r p s : ℕ}

theorem normalized_graph_transform (c : R → k) (one : R)
    (b : Fin s → Formula (R ⊕ Fin p) (Fin 3 × Fin r))
    (x y : Fin p → Ω) (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (changeFrame : ∀ z, holds c (coneQuery one b) (Sum.elim y z) ↔
      holds c (coneQuery one b) (Sum.elim x (Function.uncurry (inFrame f z))))
    (scale : ∀ (u : Fin 3 → Fin r → Ω) (a : Fin 3 → Ω), (∀ i, a i ≠ 0) →
      (holds c (coneQuery one b) (Sum.elim x (Function.uncurry (fun i => a i • u i))) ↔
       holds c (coneQuery one b) (Sum.elim x (Function.uncurry u))))
    (u : Fin 3 → Fin r → Ω) (hu : ∀ i, u i ≠ 0) :
    holds c (coneQuery one b) (Sum.elim y (Function.uncurry
      (fun i => normalizeProjective (f (u i)) (by simp [hu i])))) ↔
    holds c (coneQuery one b) (Sum.elim x (Function.uncurry u)) := by
  have hn (i : Fin 3) : f (u i) ≠ 0 := by simp [hu i]
  let a := fun i => (f (u i) (firstProjective _ (hn i)))⁻¹
  have ha (i : Fin 3) : a i ≠ 0 := inv_ne_zero (firstProjective_spec _ (hn i)).1
  have eq : inFrame f (Function.uncurry (fun i => normalizeProjective (f (u i)) (hn i))) =
      (fun i => a i • u i) := by
    funext i
    change f.symm (normalizeProjective (f (u i)) (hn i)) = _
    have e : normalizeProjective (f (u i)) (hn i) = a i • f (u i) := by
      funext j
      simp only [normalizeProjective, a, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [e, map_smul, LinearEquiv.symm_apply_apply]
  rw [changeFrame, eq]
  exact scale u a ha
end Q473Plus.Effect.Atlas.Query

