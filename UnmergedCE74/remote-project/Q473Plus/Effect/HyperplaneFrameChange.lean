import Q473Plus.Effect.ChartIdealAway
import Q473Plus.Effect.HyperplaneRefinement
import Q473Plus.Effect.HyperplaneLinear
import Q473Plus.Effect.SymPullCover
namespace Q473Plus.Effect.Atlas.Query
open RankTables MvPolynomial Matrix
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {m l r : ℕ}

set_option maxHeartbeats 2500000 in
theorem hyperplane_frame_change (ref : HermannBound Ω)
    (c : R → k) (one : R) (hc : c one = 1)
    (a : Fin l → Formula (R ⊕ I) (Fin r))
    (g : Fin m → Formula (R ⊕ I) (Fin r)) (q : ℕ) (x y : I → Ω)
    (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (ha : ∀ i, ∃ n, ((a i).poly (familyCoeff c x)).IsHomogeneous n)
    (hg : ∀ i, ∃ n, ((g i).poly (familyCoeff c x)).IsHomogeneous n)
    (hX : Ideal.map (symPull f).toRingHom (equations (familyCoeff c x) a) ≤
          (equations (familyCoeff c y) a).radical)
    (reduced : ∀ j, (equations (familyCoeff c y) (normalizedEquations (.inl one) a j)).IsRadical)
    (hD : Ideal.map (symPull f).toRingHom (equations (familyCoeff c x) g) =
          equations (familyCoeff c y) g)
    (pass : holds c (hyperplaneQuery one a g q) x) :
    holds c (hyperplaneQuery one a g q) y := by
  classical
  obtain ⟨M,hm⟩ := frameEquiv.surjective f.symm
  let v := fun i => ∑ j, C (M.val i j) * (X j : MvPolynomial (Fin r) Ω)
  have mat (i k : Fin r) : f.symm (Pi.single k 1) i = M.val i k := by
    rw [← hm]
    change (M.val *ᵥ Pi.single k 1) i = _
    simp [Matrix.mulVec,dotProduct,Pi.single_apply]
  have pull : symPull f = aeval v := by simp only [symPull,mat,v]
  rw [pull] at hX hD
  apply hyperplaneQuery_refinement ref c one hc a g q x y pass
  intro h hn
  refine ⟨frameHyperplane f h,frameHyperplane_ne_zero f h hn,?_⟩
  intro j E A
  let s := fun i => Ideal.Quotient.mk E (v i)
  have vanish (i : Fin l) : aeval v ((a i).poly (familyCoeff c x)) ∈ E := by
    have sub : equations (familyCoeff c y) a ≤ E := by
      rw [equations,Ideal.span_le,Set.range_subset_iff]
      intro k
      exact Ideal.subset_span ⟨k.succ,by simp [normalizedEquations]⟩
    have hrad := Ideal.radical_mono sub (hX (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i,rfl⟩)))
    exact (show E.radical ≤ E from le_of_eq (reduced j).radical) hrad
  have h1 : familyCoeff c x (Sum.inl one) = 1 := by
    simp [familyCoeff,Function.comp_def,hc]
  choose u φ hu he using fun i => linear_cover_map (familyCoeff c x) (.inl one) h1 a i E M ha vanish
  let π := fun i => (algebraMap A (Localization.Away (s i))).comp (Ideal.Quotient.mk E)
  let D := fun i => equations (familyCoeff c x) (normalizedEquations (.inl one) a i)
  let unit := fun i => (⟨u i,π i (v i),hu i,(mul_comm _ _).trans (hu i)⟩ : (Localization.Away (s i))ˣ)
  refine ⟨Fin r,s,normalized_linear_cover c one hc a y j M,id,φ,?_,?_⟩
  · intro i
    rw [Ideal.map_map,Ideal.map_map,← hD]
    exact chart_ideal_away (familyCoeff c x) g hg (π i) v (unit i)
      ((φ i).comp (Ideal.Quotient.mk (D i))) (he i)
  · intro i
    apply hyperplane_span_of_unit f h ((φ i).comp (Ideal.Quotient.mk (D i))) (π i) (unit i)
    · intro z
      change φ i (Ideal.Quotient.mk (D i) (C z)) = _
      rw [he i,eval₂Hom_C]
      rfl
    · intro k
      change φ i (Ideal.Quotient.mk (D i) (X k)) = _
      rw [he i,eval₂Hom_X']
      simp only [mat]
      rfl
end Q473Plus.Effect.Atlas.Query


