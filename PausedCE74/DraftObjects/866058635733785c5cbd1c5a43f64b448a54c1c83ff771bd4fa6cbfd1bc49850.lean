import Q473StrataActualInner

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload AlgebraicGeometry MvPolynomial CategoryTheory Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem chartInnerAvoid72 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (b q g : MvPolynomial (B ⊕ T) K) :
    ∃ j : (chartFamily (b :: E) (q*g)).X ⟶ (chartFamily E g).X,
      IsInducing j ∧ j ≫ (chartFamily E g).π = (chartFamily (b :: E) (q*g)).π ∧
      ∀ p : (chartFamily (b :: E) (q*g)).X,
        j p ∉ PrimeSpectrum.basicOpen (Ideal.Quotient.mk (chartIdeal E g) (rename some b)) ∧
        j p ∈ PrimeSpectrum.basicOpen (Ideal.Quotient.mk (chartIdeal E g) (rename some q)) := by
  have sub : chartIdeal E (q*g) ≤ chartIdeal (b :: E) (q*g) := by
    apply Ideal.span_mono
    apply Set.insert_subset_insert
    exact Set.image_mono (fun x hx => List.mem_cons.mpr (Or.inr hx))
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor sub))
  have surj : Function.Surjective (Ideal.Quotient.factor sub) := by
    intro y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ a,rfl⟩
  letI : IsClosedImmersion i :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (Ideal.Quotient.factor sub)) surj
  let j := Spec.map (CommRingCat.ofHom (chartOpenMap24 E q g).toRingHom)
  letI : IsOpenImmersion j := chartOpenImmersion24 E q g
  refine ⟨i ≫ j, j.isOpenEmbedding.isEmbedding.isInducing.comp
    i.isClosedEmbedding.isEmbedding.isInducing, ?_, ?_⟩
  · have sq : j ≫ (chartFamily E g).π = (chartFamily E (q*g)).π :=
      chartOpenMapSquare24 E q g
    rw [Category.assoc, sq]
    let u (A : List (MvPolynomial (B ⊕ T) K)) :=
      ((Ideal.Quotient.mkₐ K (chartIdeal A (q*g))).comp
        (rename (fun k : B => some (Sum.inl k)))).toRingHom
    change Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor sub)) ≫
      Spec.map (CommRingCat.ofHom (u E)) = Spec.map (CommRingCat.ofHom (u (b :: E)))
    rw [← Spec.map_comp]
    rfl
  · intro p
    let z : PrimeSpectrum (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal (b :: E) (q*g)) := p
    have mem (a : MvPolynomial (B ⊕ T) K) :
        (i ≫ j) p ∈ PrimeSpectrum.basicOpen
          (Ideal.Quotient.mk (chartIdeal E g) (rename some a)) ↔
        Ideal.Quotient.mk (chartIdeal (b :: E) (q*g)) (rename some a) ∉ z.asIdeal := by
      change Ideal.Quotient.factor sub (chartOpenMap24 E q g
        (Ideal.Quotient.mk (chartIdeal E g) (rename some a))) ∉ z.asIdeal ↔ _
      rw [chartOpenMap_rename24] <;> rfl
    constructor
    · intro h
      apply (mem b).mp h
      have hb : Ideal.Quotient.mk (chartIdeal (b :: E) (q*g)) (rename some b) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.subset_span (Or.inr ⟨b,List.mem_cons_self,rfl⟩))
      rw [hb]
      exact z.asIdeal.zero_mem
    · apply (mem q).mpr
      intro hq
      let m := Ideal.Quotient.mk (chartIdeal (b :: E) (q*g))
      have rel : m (X none * rename some (q*g) - 1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl rfl))
      rw [map_sub,map_one,map_mul, map_mul (rename some) q g, map_mul] at rel
      have one : (1 : MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal (b :: E) (q*g)) ∈
          z.asIdeal := by
        rw [← sub_eq_zero.mp rel]
        exact z.asIdeal.mul_mem_left _ (z.asIdeal.mul_mem_right _ hq)
      exact z.isPrime.ne_top (Ideal.eq_top_iff_one.mpr one)

#print axioms chartInnerAvoid72
end Q473Plus.Effect.FiniteProof.Strat23Support
