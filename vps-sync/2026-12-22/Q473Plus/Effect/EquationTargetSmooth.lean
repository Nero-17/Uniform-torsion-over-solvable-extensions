import Q473Plus.Effect.EquationTargetRelations
import Q473Plus.Effect.EquationIntersection
import Q473Plus.Effect.JacobianPresentation
import Q473Plus.Effect.SmoothAffineCover
import Q473Plus.Effect.AllChartGenerates
import Q473Plus.Effect.IntegralChartCover
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [DecidableEq K] [Encodable K] {n : ℕ}
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
theorem equation_target_smooth_integral (E : Fin n → List (Formula K (Fin n)))
    (glue : Atlas.Query.holds (algebraMap K Ω) (Atlas.Query.overlapAtlasQuery 1 E) (Empty.elim : Empty → Ω))
    (meet : Atlas.Query.holds (algebraMap K Ω) (Atlas.Query.pairMeetingQuery 1 E) (Empty.elim : Empty → Ω))
    (ne : (liveIndices E).Nonempty)
    (ok : ∀ i ∈ liveIndices E, ValidJacobianInput (E i) ∧ (chartIdealOver Ω (E i)).IsPrime) :
    IsIntegral (equationTarget E) ∧ Smooth (equationBase E) := by
  have cl := target_closed E
  let g := equationCoordinates E
  let π := equationBase E
  have r := equation_target_relations E glue (fun i hi => (ok i hi).2.isRadical)
  have hl (i : Fin n) : i ∈ liveIndices E ↔ Nonempty (g ⁻¹ᵁ coordOpen i) :=
    liveIndices_spec π g (Equiv.refl _) E r i
  have ha (i : live g) : IsAffineOpen (projectiveOpen g i) := projective_affine g π i
  have hs (i : live g) : letI := (baseRing π (projectiveOpen g i)).toAlgebra
                         IsDomain Γ(equationTarget E,projectiveOpen g i) ∧
                           Algebra.Smooth K Γ(equationTarget E,projectiveOpen g i) := by
    let _ := (baseRing π (projectiveOpen g i)).toAlgebra
    exact jacobian_presentation (ok i.val ((hl i.val).mpr i.property)).1
      (fun j => g.app _ (coordRatio j i.val)) (all_chart_generates π g (Equiv.refl _) i.val) (r i.val)
  have hp (i : live g) : ∃ x : Fin n → Ω, ∀ u, MvPolynomial.eval x (((E i.val).get u).poly (algebraMap K Ω)) = 0 :=
    (Degree.zeroLocusProduct_nonempty _).mp (ok i.val ((hl i.val).mpr i.property)).2.ne_top
  obtain ⟨k,hk⟩ := ne
  exact ⟨integral_chart_cover (projectiveOpen g) (projective_cover g) (fun i _ => ha i)
    (fun i _ => (hs i).1) (fun i j _ _ => equation_intersection E glue meet i.val j.val (hp i) (hp j))
    ⟨⟨k,(hl k).mp hk⟩,(hl k).mp hk⟩,
    smooth_of_affine_cover π (projectiveOpen g) ha (projective_cover g) (fun i => (hs i).2)⟩
end Q473Plus.Effect.Payload
