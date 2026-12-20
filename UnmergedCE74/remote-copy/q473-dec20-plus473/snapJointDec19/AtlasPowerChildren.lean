import AtlasPowerBase
import AtlasPowerLocal
import Q473Plus.Effect.StageProjection
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

/- Power branch assignments. nonebranch proves the closed residual case, towerft
   and powerlocal the indexed cases. atlas26 joins them at the actual support. -/
theorem Stage.atlasProjection (ha : AtlasLocal a) (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n) :
    ∃ p : Strata (Smaller (measure (fun _ : Ranked K => True)) ⟨a,trivial⟩),
      handles ⟨a,trivial⟩ a.family p ∧ ∀ c ∈ Machine.support p, AtlasLocal c.val.val := by
  obtain ⟨step,drop⟩ := Stage.realizedProjection s h avoid
  let Q := fun _ : Ranked K => True
  let c : Candidate (Subtype Q) := Candidate.projection n ⟨(s.realizedBranch h none).val,trivial⟩
    (fun j => ⟨(s.realizedBranch h (some j)).val,trivial⟩)
  let p := Candidate.compile (measure Q) ⟨a,trivial⟩ c drop
  refine ⟨p,handles.search c step drop,?_⟩
  intro z hz
  simp only [p,c,Candidate.compile,Machine.support] at hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact Stage.atlasBase ha s h
  · obtain ⟨j,hj⟩ := List.mem_ofFn.mp hz
    subst z
    simpa [j.isLt] using Stage.atlasPower ha s h j
#print axioms Stage.atlasProjection
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
