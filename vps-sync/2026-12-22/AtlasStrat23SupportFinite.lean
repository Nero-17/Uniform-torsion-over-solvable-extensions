import AtlasStrat23SupportMap
import AtlasStrat23DenomCode
namespace Q473Plus.Effect.FiniteProof.Strat22
open MvPolynomial Leaf19 Payload Extend19 Atlas Atlas.Query

set_option maxHeartbeats 1600000 in
theorem support_chart_finite {K B T : Type} [Field K] [Finite B] [Finite T]
    {p r : ℕ} (enc : ℕ → K) (b : B ≃ Fin p) (e : T ≃ Fin r)
    (E G : List (EquationCode (B ⊕ T)))
    (u : MvPolynomial B K →+* (MvPolynomial (Option (B ⊕ T)) K ⧸
      chartIdeal (E.map (decodeEquation enc)) (G.map (decodeEquation enc)).prod))
    (hu : u = (chartBaseMap (E.map (decodeEquation enc))
      (G.map (decodeEquation enc)).prod).toRingHom)
    [IsDomain (MvPolynomial B K ⧸ RingHom.ker u)]
    (dim : genericZero (RingHom.kerLift u)) :
    ∃ s : MvPolynomial B K, u s ≠ 0 ∧ ∀ q : EquationCode (B ⊕ T),
      decodeEquation enc q = rename (Sum.inl : B → B ⊕ T) s →
      ∀ (Ω : Type) [Field Ω] [Algebra K Ω] (a : Fin p → Ω),
      Finite {v : Fin r → Ω // holds id (tableQuery enc b e E (q :: G)) (Sum.elim v a)} := by
  subst u
  let L := E.map (decodeEquation enc)
  let g := (G.map (decodeEquation enc)).prod
  obtain ⟨s,hs,bd⟩ := support_open _ (chart_finite_type L g) dim
  refine ⟨s,hs,?_⟩
  intro q code Ω _ _ a
  apply restrictedTableFinite enc b e E G q s code _ a
  intro y hy
  refine bd Ω (Option T) (aeval y : MvPolynomial B K →ₐ[K] Ω).toRingHom _
    (chartSpecial L g y).toRingHom ?_ ?_ hy
  · exact chart_base_compat L g y (chartSpecial L g y) (chartSpecial_base L g y)
  · rintro (_|t)
    · exact ⟨_,chartSpecial_none L g y⟩
    · exact ⟨_,chartSpecial_fibre L g y t⟩

#print axioms support_chart_finite
end Q473Plus.Effect.FiniteProof.Strat22
