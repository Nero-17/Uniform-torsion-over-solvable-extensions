import Q473Plus.Effect.GeneralTypeEquation
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {K I J : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of K)) (U : J → X.Opens) [∀ i, Nonempty (U i)]
    (aff : ∀ i, IsAffineOpen (U i))

set_option maxHeartbeats 900000 in
include aff in
theorem ratio_vanishing {l m : ℕ} (g : X ⟶ projective I) (idx : J → live g)
    (sub : ∀ i, U i ≤ projectiveOpen g (idx i)) (t : J → X.functionFieldˣ)
    (d : Fin l ≃ live g) (cover : iSup U = ⊤) (C : (Fin m → Fin l) → K) :
    letI := baseField π
    let A := fun k => imageRing π (U k)
    ∀ H : Fin l → X.functionField × (∀ k, A k),
    (∀ q, H q ∈ tupleSpace A (fun k => pivots g (idx k)) t (1,0)) →
    (∀ q, (H q).1 = (pivots g (d q) : X.functionField)⁻¹) →
    (∀ j, ∀ v : A j →ₐ[K] K, ∑ w, C w * ∏ a, v ((H (w a)).2 j) = 0) →
    ∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ →
    ∃ (i : live g) (h : ⊤ ≤ y ⁻¹ᵁ projectiveOpen g i),
      ∑ w, C w * ∏ a, scalarValue y (projectiveRatio g (d (w a)) i) h = 0 := by
  letI := baseField π
  dsimp only
  intro H mem he zero y hy
  have inside : y (IsLocalRing.closedPoint K) ∈ iSup U := by rw [cover]; trivial
  obtain ⟨k,hk⟩ := TopologicalSpace.Opens.mem_iSup.mp inside
  let j := atlasMap π U aff k
  have hit : y (IsLocalRing.closedPoint K) ∈ j ''ᵁ ⊤ := by rw [atlas_range]; exact hk
  have hbase : y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K K)) := by
    rw [hy]; exact (Spec.map_id _).symm
  obtain ⟨v,rfl⟩ := point_factor π j (atlas_base π U aff k) y hbase hit
  have hu : ⊤ ≤ j ⁻¹ᵁ projectiveOpen g (idx k) := by
    intro x hx
    apply sub k
    exact (atlas_range π U aff k).le (show j x ∈ j ''ᵁ ⊤ from ⟨x,hx,rfl⟩)
  refine ⟨idx k,in_chart j v hu,?_⟩
  have cmp (q : Fin l) : scalarValue (chartPoint j v) (projectiveRatio g (d q) (idx k))
      (in_chart j v hu) = v ((H q).2 k) := by
    rw [affine_value j v hu,atlas_ratio π U aff g idx sub t k (d q) hu _ (mem q) (he q)]
  simp only [cmp]
  exact zero k v
end
end Q473Plus.Effect.Payload
