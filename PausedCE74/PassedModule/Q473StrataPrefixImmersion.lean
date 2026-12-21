import AtlasStrat23FibreLE
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload CategoryTheory AlgebraicGeometry MvPolynomial Strat22
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {K B T : Type} [Field K]

theorem selectedPrefixImmersion21 (E : List (MvPolynomial (B ⊕ T) K))
    (g : MvPolynomial (B ⊕ T) K) (s : MvPolynomial B K)
    (p : Good (chartFamily E g)) (c : Good (chartFamily (rename Sum.inl s :: E) g)) :
    (Strat22.size (chartFamily (rename Sum.inl s :: E) g)).1 ≤
      (Strat22.size (chartFamily E g)).1 ∧
    ∃ j : (chartFamily (rename Sum.inl s :: E) g).X ⟶ (chartFamily E g).X,
      IsClosedImmersion j ∧ ∀ x, (chartFamily E g).π (j x) =
        (chartFamily (rename Sum.inl s :: E) g).π x := by
  let H : List (MvPolynomial (B ⊕ T) K) := [rename Sum.inl s]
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
  have same : chartFamily (rename Sum.inl s :: E) g = chartFamily (E ++ H) g :=
    congrArg realize eq
  constructor
  · rw [same] at c ⊢
    exact childFibreLE E H g c p
  · have sub : chartIdeal E g ≤ chartIdeal (rename Sum.inl s :: E) g := by
      apply Ideal.span_mono
      apply Set.insert_subset_insert
      exact Set.image_mono (fun x hx => List.mem_cons.mpr (Or.inr hx))
    let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor sub))
    have surj : Function.Surjective (Ideal.Quotient.factor sub) := by
      intro y
      obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk _ q,rfl⟩
    refine ⟨j, IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (Ideal.Quotient.factor sub)) surj, ?_⟩
    intro x
    rfl
#print axioms selectedPrefixImmersion21
end Q473Plus.Effect.FiniteProof.Strat23Support
