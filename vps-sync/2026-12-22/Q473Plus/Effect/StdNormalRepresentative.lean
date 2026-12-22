import Q473Plus.Effect.StandardChart
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial Module RankTables
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {a b p r n d e q t : ℕ}

private theorem identity_pull {s : ℕ} (P : Ideal (MvPolynomial (Fin 1 × Fin s) Ω)) :
    Ideal.map (framePull 1 (LinearEquiv.refl Ω (Fin s → Ω))).toRingHom P = P := by
  have h : framePull 1 (LinearEquiv.refl Ω (Fin s → Ω)) =
      AlgHom.id Ω (MvPolynomial (Fin 1 × Fin s) Ω) := by
    ext i
    simp [framePull,Pi.single_apply]
  rw [h]
  change Ideal.map (RingHom.id _) P = P
  rw [Ideal.map_id]

set_option maxHeartbeats 4000000 in
theorem standard_representative (c : R → k) (one : R) (hc : c one = 1)
    (slots : (Fin (chartCount r d) × Fin (chartCount r d)) ⊕
      (Fin (chartCount n e) × Fin (chartCount n e)) ≃ Fin p)
    (P : Ideal (MvPolynomial (Fin 1 × Fin r) Ω))
    (Q : Ideal (MvPolynomial (Fin 1 × Fin n) Ω))
    (hp : StandardChart.Cut P d q) (hq : StandardChart.Cut Q e t) :
    let X := fun i j => slots (.inl (i,j))
    let Y := fun i j => slots (.inr (i,j))
    let ma := chartStandard one r d
    let mb := chartStandard one n e
    ∃ x : Fin p → Ω, holds c (chartNormalQuery one ma X q) x ∧
      holds c (chartNormalQuery one mb Y t) x ∧
      coneIdeal c (chartFormula one ma X) x = P ∧ coneIdeal c (chartFormula one mb Y) x = Q := by
  intro X Y ma mb
  obtain ⟨A,ba⟩ := chart_standard_basis (Ω := Ω) c one hc r d
  obtain ⟨B,bb⟩ := chart_standard_basis (Ω := Ω) c one hc n e
  obtain ⟨p0,p1,p2,p3,p4⟩ := hp
  obtain ⟨q0,q1,q2,q3,q4⟩ := hq
  have h := chart_move_pair c one slots ma mb A B ba bb
    (firstChartCode (q := q)) firstChartCode_injective (firstChartCode (q := t))
    firstChartCode_injective P Q p3 q3 (chart_radical P d p0 p1 p2 p4)
    (chart_radical Q e q0 q1 q2 q4) (LinearEquiv.refl Ω _) (LinearEquiv.refl Ω _)
  simp only [identity_pull] at h
  obtain ⟨x,hx,hy,ex,ey⟩ := h
  refine ⟨x,?_,?_,ex,ey⟩
  · rw [chartNormalQuery_spec c one ma X q x A ba,ex]
    exact hx
  · rw [chartNormalQuery_spec c one mb Y t x B bb,ey]
    exact hy
end Q473Plus.Effect.Atlas.Query


