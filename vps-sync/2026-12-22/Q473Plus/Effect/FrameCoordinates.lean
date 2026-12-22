import Q473Plus.Effect.CheckedPresentation
namespace Q473Plus.Effect.Atlas.Query
open RankTables Matrix
variable {Ω W : Type} [Field Ω] [AddCommGroup W] [Module Ω W] {r t : ℕ}

def inFrame (f : W ≃ₗ[Ω] (Fin r → Ω)) (z : Fin t × Fin r → Ω) : Fin t → W :=
  fun i => f.symm (fun j => z (i,j))

theorem inFrame_change (f : W ≃ₗ[Ω] (Fin r → Ω))
    (M : (Matrix (Fin r) (Fin r) Ω)ˣ) (z : Fin t × Fin r → Ω) :
    inFrame (f.trans (frameEquiv M)) (actTuple M.val z) = inFrame f z := by
  funext i
  change f.symm ((frameEquiv M).symm ((frameEquiv M) (fun j => z (i,j)))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem mark_change (f : W ≃ₗ[Ω] (Fin r → Ω))
    (M : (Matrix (Fin r) (Fin r) Ω)ˣ) (v : W) (hv : v ≠ 0) :
    ∃ h : M.val.mulVec (normalizeProjective (f v) (by simp [hv])) ≠ 0,
      normalizeProjective ((f.trans (frameEquiv M)) v) (by simp [hv]) =
        normalizeProjective (M.val.mulVec (normalizeProjective (f v) (by simp [hv]))) h := by
  have hn : f v ≠ 0 := by simp [hv]
  have hn' : (frameEquiv M) (f v) ≠ 0 := by simp [hv]
  have he : normalizeProjective (f v) hn =
      ((f v) (firstProjective (f v) hn))⁻¹ • f v := by
    ext i
    simp [normalizeProjective,div_eq_mul_inv,mul_comm]
  have hnz := inv_ne_zero (firstProjective_spec (f v) hn).1
  have hm : M.val.mulVec (normalizeProjective (f v) hn) =
      ((f v) (firstProjective (f v) hn))⁻¹ • ((frameEquiv M) (f v)) := by
    change (frameEquiv M) _ = _
    rw [he,map_smul]
  have aux (y : Fin r → Ω) (e : y = ((f v) (firstProjective (f v) hn))⁻¹ • ((frameEquiv M) (f v))) :
      ∃ hy : y ≠ 0, normalizeProjective ((frameEquiv M) (f v)) hn' = normalizeProjective y hy := by
    subst y
    exact ⟨smul_ne_zero hnz hn', (normalizeProjective_scale _ hn' _ hnz).symm⟩
  exact aux _ hm
end Q473Plus.Effect.Atlas.Query
