import Mathlib

namespace Q473.Smooth1240
open AlgebraicGeometry CategoryTheory Polynomial Topology
open scoped Polynomial

private def ConeAt {X : Type*} [TopologicalSpace X] (x : X) : Prop :=
  ∀ y z : X, y ⤳ x → z ⤳ x → ∃ w : X, w ⤳ y ∧ w ⤳ z

private theorem cone_open {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsOpenEmbedding f) (x : X) : ConeAt (f x) ↔ ConeAt x := by
  constructor
  · intro h y z hy hz
    obtain ⟨w,hw,hw'⟩ := h _ _ (hy.map hf.continuous) (hz.map hf.continuous)
    obtain ⟨u, hu, rfl⟩ := hf.generalizingMap hw
    exact ⟨u, hu, hf.isInducing.specializes_iff.mp hw'⟩
  · intro h y z hy hz
    obtain ⟨u, hu, rfl⟩ := hf.generalizingMap hy
    obtain ⟨v, hv, rfl⟩ := hf.generalizingMap hz
    obtain ⟨w,hw,hw'⟩ := h u v hu hv
    exact ⟨f w, hw.map hf.continuous, hw'.map hf.continuous⟩

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

private theorem factor_at (m : PrimeSpectrum R[X]) (f : R[X]) (hf : f ≠ 0)
    (hm : f ∈ m.asIdeal) (hd : derivative f ∉ m.asIdeal) :
    ∃ r : R[X], Prime r ∧ r ∣ f ∧
      ∀ q : PrimeSpectrum R[X], q ≤ m → f ∈ q.asIdeal → r ∈ q.asIdeal := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hf rfl).elim
  | h₂ a ha => exact (m.asIdeal.notMem_of_isUnit ha hm).elim
  | h₃ a p ha hp ih =>
    rw [derivative_mul] at hd
    by_cases h : p ∈ m.asIdeal
    · have hn : a ∉ m.asIdeal := fun ha' => hd (m.asIdeal.add_mem
        (m.asIdeal.mul_mem_left _ ha') (m.asIdeal.mul_mem_right _ h))
      refine ⟨p,hp,dvd_mul_right _ _,?_⟩
      intro q hq he
      exact (q.isPrime.mem_or_mem he).resolve_right (fun e => hn (hq e))
    · have he := (m.isPrime.mem_or_mem hm).resolve_left h
      have hn : derivative a ∉ m.asIdeal := fun ha' => hd (m.asIdeal.add_mem
        (m.asIdeal.mul_mem_left _ he) (m.asIdeal.mul_mem_left _ ha'))
      obtain ⟨r,hr,hr',H⟩ := ih ha he hn
      refine ⟨r,hr,dvd_mul_of_dvd_right hr' _,?_⟩
      intro q hq hqa
      exact H q hq ((q.isPrime.mem_or_mem hqa).resolve_left (fun e => h (hq e)))

private theorem cone_root (P : StandardEtalePair R) (x : PrimeSpectrum (AdjoinRoot P.f))
    (hx : AdjoinRoot.mk P.f P.g ∉ x.asIdeal) : ConeAt x := by
  let j := AdjoinRoot.mk P.f
  let m := PrimeSpectrum.comap j x
  have hf (y : PrimeSpectrum (AdjoinRoot P.f)) :
      P.f ∈ (PrimeSpectrum.comap j y).asIdeal := by
    change AdjoinRoot.mk P.f P.f ∈ y.asIdeal
    rw [AdjoinRoot.mk_self]
    exact y.asIdeal.zero_mem
  have hd : derivative P.f ∉ m.asIdeal := by
    intro e
    obtain ⟨u,v,n,he⟩ := P.cond
    have hn : P.g ^ n ∈ m.asIdeal := by
      rw [← he]
      exact m.asIdeal.add_mem (m.asIdeal.mul_mem_right u e) (m.asIdeal.mul_mem_right v (hf x))
    exact hx (m.isPrime.mem_of_pow_mem _ hn)
  obtain ⟨r,hr,hrf,H⟩ := factor_at m P.f P.monic_f.ne_zero (hf x) hd
  let t : PrimeSpectrum R[X] :=
    ⟨Ideal.span {r}, Ideal.isPrime_span_singleton_of_prime hr⟩
  have ht : t ∈ Set.range (PrimeSpectrum.comap j) := by
    letI : t.asIdeal.IsPrime := t.isPrime
    let q : AdjoinRoot P.f →+* (R[X] ⧸ t.asIdeal) :=
      Ideal.Quotient.lift (Ideal.span {P.f}) (Ideal.Quotient.mk t.asIdeal)
        (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton.mpr (hrf.trans (Ideal.mem_span_singleton.mp ha))))
    let z : PrimeSpectrum (R[X] ⧸ t.asIdeal) := ⟨⊥, inferInstance⟩
    refine ⟨PrimeSpectrum.comap q z, ?_⟩
    apply PrimeSpectrum.ext
    ext a
    change Ideal.Quotient.mk t.asIdeal a = 0 ↔ a ∈ t.asIdeal
    exact Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨w,hw⟩ := ht
  have lower (y : PrimeSpectrum (AdjoinRoot P.f)) (hy : y ⤳ x) : w ⤳ y := by
    have emb := PrimeSpectrum.isEmbedding_comap_of_surjective _ j AdjoinRoot.mk_surjective
    apply emb.isInducing.specializes_iff.mp
    rw [hw, ← PrimeSpectrum.le_iff_specializes]
    apply Ideal.span_le.mpr
    exact Set.singleton_subset_iff.mpr
      (H _ ((PrimeSpectrum.le_iff_specializes _ _).mpr (hy.map emb.continuous)) (hf y))
  exact fun y z hy hz => ⟨w, lower y hy, lower z hz⟩

private theorem cone_etale {S : Type*} [CommRing S] [Algebra R S]
    [Algebra.IsStandardEtale R S] (x : PrimeSpectrum S) : ConeAt x := by
  let P : StandardEtalePresentation R S := Classical.choice inferInstance
  let e := PrimeSpectrum.homeomorphOfRingEquiv
    (P.equivRing.trans P.P.equivAwayAdjoinRoot).toRingEquiv
  let g := AdjoinRoot.mk P.f P.g
  apply (cone_open e.isOpenEmbedding x).mp
  apply (cone_open (PrimeSpectrum.localization_away_isOpenEmbedding
    (Localization.Away g) g) (e x)).mp
  apply cone_root P.P
  apply (PrimeSpectrum.mem_basicOpen g _).mp
  have hmem : PrimeSpectrum.comap (algebraMap (AdjoinRoot P.f) (Localization.Away g)) (e x) ∈
      Set.range (PrimeSpectrum.comap (algebraMap (AdjoinRoot P.f) (Localization.Away g))) :=
    ⟨e x, rfl⟩
  rw [PrimeSpectrum.localization_away_comap_range (Localization.Away g) g] at hmem
  exact hmem

private theorem cone_affine {k S : Type*} [Field k] [CommRing S] [Algebra k S]
    [Algebra.Smooth k S] (x : PrimeSpectrum S) : ConeAt x := by
  obtain ⟨f,hf,n,alg,tower,et⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := x.asIdeal)
  have hx : x ∈ Set.range (PrimeSpectrum.comap (algebraMap S (Localization.Away f))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away f) f]
    exact (PrimeSpectrum.mem_basicOpen f x).mpr hf
  obtain ⟨y,hy⟩ := hx
  rw [← hy]
  exact (cone_open (PrimeSpectrum.localization_away_isOpenEmbedding
    (Localization.Away f) f) y).mpr (cone_etale (R := MvPolynomial (Fin n) k) y)

private theorem cone_spec {k : Type*} [Field k] {S : CommRingCat}
    (π : Spec S ⟶ Spec (CommRingCat.of k)) [Smooth π] (x : Spec S) : ConeAt x := by
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = π := ⟨_, Spec.map_preimage _⟩
  have hs : φ.hom.Smooth := (HasRingHomProperty.Spec_iff (P := @Smooth)).mp inferInstance
  letI : Algebra k S := φ.hom.toAlgebra
  letI : Algebra.Smooth k S := hs.toAlgebra
  exact cone_affine (k := k) (S := S) x

theorem smooth_components {k : Type*} [Field k] {X : Scheme}
    (π : X ⟶ Spec (CommRingCat.of k)) [Smooth π] :
    (irreducibleComponents X).Pairwise Disjoint := by
  have localCone (x : X) : ConeAt x := by
    obtain ⟨i,y,rfl⟩ := X.affineCover.exists_eq x
    have hs : Smooth (X.affineCover.f i ≫ π) := inferInstance
    exact (cone_open (X.affineCover.f i).isOpenEmbedding y).mpr
      (@cone_spec k _ _ (X.affineCover.f i ≫ π) hs y)
  intro A hA B hB hne
  apply Set.disjoint_left.mpr
  intro x hx hx'
  change Maximal IsIrreducible A at hA
  change Maximal IsIrreducible B at hB
  have ga := hA.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents A hA)
  have gb := hB.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents B hB)
  obtain ⟨w,ha,hb⟩ := localCone x _ _ (ga.specializes hx) (gb.specializes hx')
  have ea : A = closure {w} := hA.eq_of_subset isIrreducible_singleton.closure
    (fun _ hy => specializes_iff_mem_closure.mp (ha.trans (ga.specializes hy)))
  have eb : B = closure {w} := hB.eq_of_subset isIrreducible_singleton.closure
    (fun _ hy => specializes_iff_mem_closure.mp (hb.trans (gb.specializes hy)))
  exact hne (ea.trans eb.symm)

end Q473.Smooth1240
