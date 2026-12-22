import AtlasStrat23FibreLE

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked CategoryTheory AlgebraicGeometry MvPolynomial Strat22
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {K B T : Type} [Field K]

theorem closedPrefixLex (E H : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    (h : Good (chartFamily (H ++ E) g)) (hp : Good (chartFamily E g))
    (drop : (size (chartFamily (H ++ E) g)).2 < (size (chartFamily E g)).2) :
    Prod.Lex (· < ·) (· < ·) (size (chartFamily (H ++ E) g)) (size (chartFamily E g)) := by
  have eq : chartIdeal (H ++ E) g = chartIdeal (E ++ H) g := by
    apply le_antisymm <;> apply Ideal.span_mono <;> apply Set.insert_subset_insert <;>
      apply Set.image_mono <;> intro p hp' <;> exact List.mem_append.mpr (List.mem_append.mp hp').symm
  let realize (I : Ideal (MvPolynomial (Option (B ⊕ T)) K)) : GeometricFamily K :=
    let j : MvPolynomial B K →ₐ[K] (MvPolynomial (Option (B ⊕ T)) K ⧸ I) :=
      (Ideal.Quotient.mkₐ K _).comp (rename (fun b => some (Sum.inl b)))
    let π := Spec.map (CommRingCat.ofHom j.toRingHom)
    ⟨Spec (CommRingCat.of (MvPolynomial (Option (B ⊕ T)) K ⧸ I)),
      Spec (CommRingCat.of (MvPolynomial B K)), π,
      Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial B K))),
      closure (Set.range π), Set.univ⟩
  have same : chartFamily (H ++ E) g = chartFamily (E ++ H) g := congrArg realize eq
  rw [same] at h drop ⊢
  exact rankDrops (childFibreLE E H g h hp) drop

theorem closedConsLex (E : List (MvPolynomial (B ⊕ T) K)) (q g : MvPolynomial (B ⊕ T) K)
    (h : Good (chartFamily (q :: E) g)) (hp : Good (chartFamily E g))
    (drop : (size (chartFamily (q :: E) g)).2 < (size (chartFamily E g)).2) :
    Prod.Lex (· < ·) (· < ·) (size (chartFamily (q :: E) g)) (size (chartFamily E g)) :=
  closedPrefixLex E [q] g h hp drop

#print axioms closedConsLex
end Q473Plus.Effect.FiniteProof.Strat23Support
