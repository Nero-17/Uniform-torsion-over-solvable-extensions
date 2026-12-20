import Q473Plus.Effect.CubeVolume

namespace Q473Plus.Effect.RankTables

/-- Minkowski II for the closed coordinate cube, with lattice covolume
expressed as the square root of the Gram determinant. -/
def coordinateCubeMinima24 : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ b : Fin r → EuclideanSpace ℝ (Fin r),
    LinearIndependent ℝ b →
    ∃ μ : Fin r → ℝ, (∀ i, 0 < μ i) ∧
      (∏ i, μ i) ≤ Real.sqrt |(Matrix.gram ℝ b).det| ∧
      ∀ i, ∃ u : Fin (i.val+1) → EuclideanSpace ℝ (Fin r), LinearIndependent ℝ u ∧
        ∀ t, (∃ c : Fin r → ℤ, u t = ∑ l, c l • b l) ∧
          ∀ l, |u t l| ≤ μ i

theorem towerEnd24_cube_reference (cube : coordinateCubeMinima24) : CubeMinimaReference := by
  intro r hr V _ _ _ b hb e
  let W := Submodule.span ℝ (Set.range b)
  let v : Fin r → W := fun i => ⟨b i, Submodule.subset_span (Set.mem_range_self i)⟩
  let pull : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] V :=
    W.subtype.comp e.symm.toLinearEquiv.toLinearMap
  have cancel (i : Fin r) : pull (e (v i)) = b i := by
    change (e.symm (e (v i)) : W).val = b i
    rw [e.symm_apply_apply]
  have hi : LinearIndependent ℝ (fun i => e (v i)) := by
    apply LinearIndependent.of_comp pull
    simpa only [Function.comp_def, cancel] using hb
  have hg : Matrix.gram ℝ (fun i => e (v i)) = Matrix.gram ℝ b := by
    ext i j
    change inner ℝ (e (v i)) (e (v j)) = inner ℝ (v i) (v j)
    exact e.inner_map_map (v i) (v j)
  obtain ⟨μ, pos, bound, hit⟩ := cube r hr _ hi
  rw [hg] at bound
  refine ⟨μ, pos, bound, ?_⟩
  intro i
  obtain ⟨u, hu, box⟩ := hit i
  have hinj : Function.Injective pull := Subtype.val_injective.comp e.symm.injective
  refine ⟨pull ∘ u, hu.map' pull (LinearMap.ker_eq_bot.mpr hinj), ?_⟩
  intro t
  obtain ⟨⟨c, hc⟩, hbox⟩ := box t
  constructor
  · refine ⟨c, ?_⟩
    change pull (u t) = _
    rw [hc, map_sum]
    simp only [map_zsmul, cancel]
  · refine ⟨(e.symm (u t)).property, ?_⟩
    change ∀ l, |e (e.symm (u t)) l| ≤ μ i
    rw [e.apply_symm_apply]
    exact hbox

#print axioms towerEnd24_cube_reference
end Q473Plus.Effect.RankTables
