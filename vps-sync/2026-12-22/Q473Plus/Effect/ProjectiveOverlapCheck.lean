import Q473Plus.Effect.NormalChartEval
import Q473Plus.Effect.AllPatchPoint
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas
variable {K I : Type} [Field K] [Fintype I] (Ω : Type) [Field Ω] [Algebra K Ω] {n : ℕ}
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
    [IsClosedImmersion (prod.lift π g)]
    (e : Fin n ≃ I) (E : Fin n → List (Formula K (Fin n)))
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
theorem projective_overlap_check (r : allPatchRelations π g e E) :
    Atlas.Query.holds (algebraMap K Ω) (Atlas.Query.overlapAtlasQuery 1 E) (Empty.elim : Empty → Ω) := by
  apply (Atlas.Query.overlapAtlasQuery_spec (algebraMap K Ω) 1 (map_one _) E).mpr
  intro i x hx
  obtain ⟨y,hy,hv,val⟩ := all_patch_point_eval π g e E r i x (by
    intro p hp
    obtain ⟨u,rfl⟩ := List.mem_iff_get.mp hp
    exact hx u)
  let a : live g := ⟨e i,⟨⟨y (IsLocalRing.closedPoint Ω),hv
    (show IsLocalRing.closedPoint Ω ∈ (⊤ : (Spec (CommRingCat.of Ω)).Opens) from trivial)⟩⟩⟩
  let w := fun k => chartScalar y hv (allRatio g k a)
  have hw : hasCoordinates (y ≫ g) w := all_coordinates g y a hv
  have h (k : Fin n) : w (e k) = x k := val k
  constructor
  · rw [← h i]
    change chartScalar y hv (allRatio g a.val a) = 1
    rw [all_ratio_self]
    simp [chartScalar]
  intro j hj u
  have z := normal_chart_eval π g e E r y hy w hw j (by rw [h];exact hj) u
  simpa only [h] using z
end Q473Plus.Effect.Payload
