import Q473Plus.Effect.StdMacRow
import Q473Plus.Effect.ChartProjection
import Q473Plus.Effect.StdNormalDim
import Q473Plus.Effect.ChartMonomialBasis

namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas.Query MvPolynomial Module

set_option maxHeartbeats 1200000 in
theorem macRelation_dim {Ω : Type} [Field Ω] (r d q : ℕ)
    (v : Fin (chartCount r d) × Fin (chartCount r d) → Ω)
    (D : Submodule Ω (Fin (chartCount r d) → Ω))
    (hv : chartNormal (firstChartCode (q := q)) D (fun i j => v (i,j))) :
    finrank Ω (Submodule.span Ω (Set.range (macRelation r d v))) + q = chartCount r d := by
  classical
  have dim := normal_finrank _ _ _ hv
  obtain ⟨pick,a,hi,_,ha,he⟩ := hv
  have hp (i) : D.mkQ (chartProjection pick a i) = D.mkQ (Pi.single i 1) := by
    simp only [chartProjection,map_sum,map_smul]
    exact ha i
  have span := chartProjection_span D pick a hp hi
  obtain ⟨L,hL⟩ := chart_monomial_basis (K := Ω)
    ((chartExpEnum r d).trans (chartExpMap r d))
  let F := (homogeneousSubmodule (Fin 1 × Fin r) Ω d).subtype.comp L.toLinearMap
  have inj : Function.Injective F := fun _ _ h => L.injective (Subtype.ext h)
  have basis (i) : F (Pi.single i 1) = monomial (macExp r d i) 1 := hL i
  have rows : F ∘ (fun i => Pi.single i 1 - chartProjection pick a i) =
      macRelation r d v := by
    funext i
    have proj : chartProjection pick a i =
        ∑ j, v (i,j) • (Pi.single j 1 : Fin (chartCount r d) → Ω) := by
      rw [← show (fun j => v (i,j)) = chartProjection pick a i from he i]
      funext k
      simp [Finset.sum_apply,Pi.single_apply]
    simp only [Function.comp_apply,proj,map_sub,map_sum,map_smul,basis,macRelation]
  have image : D.map F = Submodule.span Ω (Set.range (macRelation r d v)) := by
    rw [span,Submodule.map_span,← Set.range_comp,rows]
  rw [← image,← (Submodule.equivMapOfInjective F inj D).finrank_eq,add_comm,
    ← dim,Submodule.finrank_quotient_add_finrank]
  simp

end Q473Plus.Effect.RankTables.StandardChart


