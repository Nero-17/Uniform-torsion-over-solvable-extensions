import AtlasStrat23SupportDrop

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload AlgebraicGeometry MvPolynomial Strat22
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {K B T : Type} [Field K]

theorem chart_support_double_prefix_drop (E : List (MvPolynomial (B ⊕ T) K))
    (g : MvPolynomial (B ⊕ T) K) (s : MvPolynomial B K)
    (b : MvPolynomial (B ⊕ T) K) [IsDomain (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g)]
    (nz : Ideal.Quotient.mk (chartIdeal E g)
      (rename (fun b : B => some (Sum.inl b)) s) ≠ 0)
    (p : Good (chartFamily E g)) (c : Good (chartFamily (rename Sum.inl s :: b :: E) g)) :
    (Strat22.size (chartFamily (rename Sum.inl s :: b :: E) g)).2 <
      (Strat22.size (chartFamily E g)).2 := by
  let H : List (MvPolynomial (B ⊕ T) K) := [rename Sum.inl s,b]
  have eq : chartIdeal (H ++ E) g = chartIdeal (E ++ H) g := by
    apply le_antisymm <;> apply Ideal.span_mono <;> apply Set.insert_subset_insert <;>
      apply Set.image_mono <;> intro q hq <;> exact List.mem_append.mpr (List.mem_append.mp hq).symm
  let realize (I : Ideal (MvPolynomial (Option (B ⊕ T)) K)) : GeometricFamily K :=
    let j : MvPolynomial B K →ₐ[K] (MvPolynomial (Option (B ⊕ T)) K ⧸ I) :=
      (Ideal.Quotient.mkₐ K _).comp (rename (fun b => some (Sum.inl b)))
    let π := Spec.map (CommRingCat.ofHom j.toRingHom)
    ⟨Spec (CommRingCat.of (MvPolynomial (Option (B ⊕ T)) K ⧸ I)),
      Spec (CommRingCat.of (MvPolynomial B K)), π,
      Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial B K))),
      closure (Set.range π), Set.univ⟩
  have same : chartFamily (rename Sum.inl s :: b :: E) g = chartFamily (E ++ H) g :=
    congrArg realize eq
  rw [same] at c ⊢
  exact chart_support_drop E H g s nz (by simp [H]) p c

#print axioms chart_support_double_prefix_drop
end Q473Plus.Effect.FiniteProof.Strat23Support

