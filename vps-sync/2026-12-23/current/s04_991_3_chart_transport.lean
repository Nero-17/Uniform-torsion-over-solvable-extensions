import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

noncomputable section
namespace Q473.CE74.ChartTransport991

variable {B S T : Scheme.{u}} (π : B ⟶ S) (i : T ⟶ S) (U : B.Opens)

/-- For the field extension take S = Spec k and T = Spec K. -/
abbrev chart : pullback (U.ι ≫ π) i ⟶ pullback π i :=
  pullback.map (U.ι ≫ π) i π i U.ι (𝟙 T) (𝟙 S) (by simp) (by simp)

theorem chart_range :
    Set.range (chart π i U) = (pullback.fst π i) ⁻¹' (U : Set B) := by
  unfold chart
  rw [Scheme.Pullback.range_map, Scheme.Opens.range_ι]
  ext z
  constructor
  · exact fun h => h.1
  · intro hz
    exact ⟨hz, pullback.snd π i z, rfl⟩

theorem unique_lift (x : ↥(pullback π i)) (hx : pullback.fst π i x ∈ U) :
    ∃! z : ↥(pullback (U.ι ≫ π) i), chart π i U z = x := by
  have hm : x ∈ Set.range (chart π i U) := by
    rw [chart_range]
    exact hx
  obtain ⟨z, hz⟩ := hm
  exact ⟨z, hz, fun y hy => (chart π i U).isOpenEmbedding.injective (hy.trans hz.symm)⟩

theorem chart_fst (z : ↥(pullback (U.ι ≫ π) i)) :
    pullback.fst π i (chart π i U z) = U.ι (pullback.fst (U.ι ≫ π) i z) := by
  have h : chart π i U ≫ pullback.fst π i = pullback.fst (U.ι ≫ π) i ≫ U.ι := by
    simp [chart, pullback.map]
  exact congrArg (fun f : pullback (U.ι ≫ π) i ⟶ B => f z) h

def act (a : T ⟶ T) (ha : a ≫ i = i) : pullback π i ⟶ pullback π i :=
  pullback.lift (pullback.fst π i) (pullback.snd π i ≫ a)
    (by rw [Category.assoc, ha, pullback.condition])

theorem act_fst (a : T ⟶ T) (ha : a ≫ i = i) :
    act π i a ha ≫ pullback.fst π i = pullback.fst π i := by
  simp [act]

theorem act_snd (a : T ⟶ T) (ha : a ≫ i = i) :
    act π i a ha ≫ pullback.snd π i = pullback.snd π i ≫ a := by
  simp [act]

theorem equivariant (a : T ⟶ T) (ha : a ≫ i = i) :
    act (U.ι ≫ π) i a ha ≫ chart π i U = chart π i U ≫ act π i a ha := by
  apply pullback.hom_ext <;> simp [act, chart, pullback.map]

theorem equivariant_apply (a : T ⟶ T) (ha : a ≫ i = i)
    (z : ↥(pullback (U.ι ≫ π) i)) :
    chart π i U (act (U.ι ≫ π) i a ha z) = act π i a ha (chart π i U z) := by
  exact congrArg (fun f : pullback (U.ι ≫ π) i ⟶ pullback π i => f z)
    (equivariant π i U a ha)

theorem chart_transport (x y : ↥(pullback π i))
    (hxy : pullback.fst π i x = pullback.fst π i y)
    (hx : pullback.fst π i x ∈ U) :
    ∃ x' y' : ↥(pullback (U.ι ≫ π) i),
      chart π i U x' = x ∧ chart π i U y' = y ∧
      (∀ z, chart π i U z = x → z = x') ∧
      (∀ z, chart π i U z = y → z = y') ∧
      pullback.fst (U.ι ≫ π) i x' = pullback.fst (U.ι ≫ π) i y' ∧
      ∀ (a : T ⟶ T) (ha : a ≫ i = i),
        act (U.ι ≫ π) i a ha x' = y' ↔ act π i a ha x = y := by
  have hy : pullback.fst π i y ∈ U := hxy ▸ hx
  obtain ⟨x', ex, ux⟩ := unique_lift π i U x hx
  obtain ⟨y', ey, uy⟩ := unique_lift π i U y hy
  refine ⟨x', y', ex, ey, ux, uy, ?_, ?_⟩
  · apply U.ι.isOpenEmbedding.injective
    rw [← chart_fst, ← chart_fst, ex, ey, hxy]
  · intro a ha
    rw [← (chart π i U).isOpenEmbedding.injective.eq_iff,
      equivariant_apply, ex, ey]

end Q473.CE74.ChartTransport991
