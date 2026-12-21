import ImageLevel473

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

private noncomputable def audit03Linear {N r : ℕ} [NeZero N]
    (e : (Fin r → ZMod N) ≃+ (Fin r → ZMod N)) :
    (Fin r → ZMod N) ≃ₗ[ZMod N] (Fin r → ZMod N) where
  toAddEquiv := e
  map_smul' := by
    intro c v
    change e (c • v) = c • e v
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

theorem audit03_level_degree {K : Type} [Field K] [NumberField K]
    (analytic : GeometricUniformisation) (X : AbelianVariety K) (N : ℕ) [NeZero N]
    (d : ℕ) (small : Module.finrank ℚ K ≤ d) :
    Module.finrank ℚ ↥(IntermediateField.fixedField (metricLevelStabilizer X N)) ≤
      d * Nat.card ((Fin (2 * X.dim) → ZMod N) ≃ₗ[ZMod N] (Fin (2 * X.dim) → ZMod N)) := by
  classical
  obtain ⟨j, uniform, _⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).1 X
  let T := ↥(division X.Points N)
  let V := Fin (2 * X.dim) → ZMod N
  let e : T ≃+ V := X.divisionEquiv j uniform N (Nat.pos_of_ne_zero (NeZero.ne N))
  let addAct : ↥(tower74_rep X N).range → (T ≃+ T) := fun g =>
    { toEquiv := g.val
      map_add' := by
        intro x y
        obtain ⟨σ,hσ⟩ := g.property
        rw [← hσ]
        exact Subtype.ext (smul_add σ x.val y.val) }
  let f : ↥(tower74_rep X N).range → (V ≃ₗ[ZMod N] V) :=
    fun g => audit03Linear ((e.symm.trans (addAct g)).trans e)
  have inj : Function.Injective f := by
    intro g h eq
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have hx := congrArg (fun a : V ≃ₗ[ZMod N] V => a (e x)) eq
    change e (g.val (e.symm (e x))) = e (h.val (e.symm (e x))) at hx
    rw [e.symm_apply_apply] at hx
    exact e.injective hx
  letI : Finite (V ≃ₗ[ZMod N] V) :=
    Finite.of_injective (fun a : V ≃ₗ[ZMod N] V => (a : V → V))
      (fun _ _ h => LinearEquiv.ext (congrFun h))
  obtain ⟨fin, _, degree⟩ := tower74_field_degree analytic X N
  letI := fin
  rw [← Module.finrank_mul_finrank ℚ K, degree]
  exact Nat.mul_le_mul small (Nat.card_le_card_of_injective f inj)

#print axioms audit03_level_degree
end Q473Plus.Effect.RankTables

