import Q473StrataActualInner

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload AlgebraicGeometry MvPolynomial CategoryTheory Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private theorem avoidSpecNative {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    {Y : Scheme.{0}} (f : R →+* S) (h : S →+* A)
    (op : IsOpenImmersion (Spec.map (CommRingCat.ofHom f)))
    (surj : Function.Surjective h)
    (p : Spec (CommRingCat.of R) ⟶ Y) (t : Spec (CommRingCat.of S) ⟶ Y)
    (u : Spec (CommRingCat.of A) ⟶ Y)
    (sq : Spec.map (CommRingCat.ofHom f) ≫ p = t)
    (sq' : Spec.map (CommRingCat.ofHom h) ≫ t = u)
    (b q : R) (hb : h (f b) = 0) (hq : IsUnit (f q)) :
    ∃ j : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of R),
      IsInducing j ∧ j ≫ p = u ∧ ∀ z : Spec (CommRingCat.of A),
      j z ∉ PrimeSpectrum.basicOpen b ∧ j z ∈ PrimeSpectrum.basicOpen q := by
  let i := Spec.map (CommRingCat.ofHom h)
  let j := Spec.map (CommRingCat.ofHom f)
  letI : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom h) surj
  letI : IsOpenImmersion j := op
  refine ⟨i ≫ j, j.isOpenEmbedding.isEmbedding.isInducing.comp
    i.isClosedEmbedding.isEmbedding.isInducing, ?_, ?_⟩
  · exact (Category.assoc i j p).trans ((congrArg (fun v => i ≫ v) sq).trans sq')
  · intro z
    let P : PrimeSpectrum A := z
    change (¬ h (f b) ∉ P.asIdeal) ∧ h (f q) ∉ P.asIdeal
    constructor
    · intro hn
      rw [hb] at hn
      exact hn P.asIdeal.zero_mem
    · intro hm
      exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm (hq.map h))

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

  have surj : Function.Surjective (Ideal.Quotient.factor sub) := by
    intro y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ a,rfl⟩
  refine avoidSpecNative (chartOpenMap24 E q g).toRingHom (Ideal.Quotient.factor sub)
    (chartOpenImmersion24 E q g) surj (chartFamily E g).π (chartFamily E (q*g)).π
    (chartFamily (b :: E) (q*g)).π (chartOpenMapSquare24 E q g) ?_
    (Ideal.Quotient.mk (chartIdeal E g) (rename some b))
    (Ideal.Quotient.mk (chartIdeal E g) (rename some q)) ?_ (chartOpenUnit24 E q g)
  · let u (A : List (MvPolynomial (B ⊕ T) K)) :=
      ((Ideal.Quotient.mkₐ K (chartIdeal A (q*g))).comp
        (rename (fun k : B => some (Sum.inl k)))).toRingHom
    change Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor sub)) ≫
      Spec.map (CommRingCat.ofHom (u E)) = Spec.map (CommRingCat.ofHom (u (b :: E)))
    rw [← Spec.map_comp]
    rfl
  · change Ideal.Quotient.factor sub (chartOpenMap24 E q g
      (Ideal.Quotient.mk (chartIdeal E g) (rename some b))) = 0
    rw [chartOpenMap_rename24]
    change Ideal.Quotient.mk (chartIdeal (b :: E) (q*g)) (rename some b) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Or.inr ⟨b,List.mem_cons_self,rfl⟩))

#print axioms chartInnerAvoid72
end Q473Plus.Effect.FiniteProof.Strat23Support
