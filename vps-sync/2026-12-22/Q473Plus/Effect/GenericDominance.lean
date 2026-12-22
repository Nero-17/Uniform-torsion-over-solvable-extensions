import Q473Plus.Effect.CandidateDominance
import Q473Plus.Effect.ChartPoint
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Topology CategoryTheory AlgebraicGeometry Atlas MvPolynomial PrimeSpectrum
variable {A R K : Type} [CommRing A] [IsDomain A] [CommRing R] [Field K] [Algebra K A]
  {d : ℕ}

def zeroPrime (A : Type) [CommRing A] [IsDomain A] : PrimeSpectrum A := ⟨⊥,inferInstance⟩

theorem generic_basic {U : Set (PrimeSpectrum A)} (hu : IsConstructible U) (h : zeroPrime A ∈ U) :
    ∃ b : A, b ≠ 0 ∧ (basicOpen b : Set (PrimeSpectrum A)) ⊆ U := by
  obtain ⟨S,rfl⟩ := exists_constructibleSetData_iff.mpr hu
  unfold ConstructibleSetData.toSet at h ⊢
  obtain ⟨C,hC⟩ := Set.mem_iUnion.mp h
  obtain ⟨hS,hz⟩ := Set.mem_iUnion.mp hC
  refine ⟨C.f,?_,?_⟩
  · intro e
    exact hz.2 (Set.singleton_subset_iff.mpr (by rw [e]; exact Ideal.zero_mem _))
  · intro z hzb
    refine Set.mem_iUnion.mpr ⟨C,Set.mem_iUnion.mpr ⟨hS,?_,?_⟩⟩
    · exact Set.Subset.trans (show Set.range C.g ⊆ (⊥ : Ideal A) from hz.1)
        (show (⊥ : Ideal A) ≤ z.asIdeal from bot_le)
    · exact fun he => hzb (he (Set.mem_singleton _))

theorem generic_image_iff (σ : A →+* R) :
    zeroPrime A ∈ Set.range (PrimeSpectrum.comap σ) ↔ Function.Injective σ := by
  constructor
  · rintro ⟨w,hw⟩
    rw [RingHom.injective_iff_ker_eq_bot,← le_bot_iff]
    intro x hx
    change x ∈ (zeroPrime A).asIdeal
    rw [← hw]
    change σ x ∈ w.asIdeal
    rw [RingHom.mem_ker.mp hx]
    exact Ideal.zero_mem _
  · intro hi
    have le : Ideal.comap σ (⊥ : Ideal R) ≤ (⊥ : Ideal A) := by
      intro b hb
      exact hi ((show σ b = 0 from hb).trans (map_zero σ).symm)
    obtain ⟨Q,_,hQ,hq⟩ := Ideal.exists_ideal_comap_le_prime _ _ le
    exact ⟨⟨Q,hQ⟩,PrimeSpectrum.ext (le_bot_iff.mp hq)⟩
variable (x : Fin d → A) (U : Set (PrimeSpectrum A))
def signedImage (U : Set (PrimeSpectrum A)) (b : Bool) := if b then U else Uᶜ

def genericTest (solve : Query K Empty → Bool) (E : List (Formula K (Fin d)))
    (target : Query K (Fin d)) (v : Bool × Formula K (Fin d)) : Bool :=
  let q := if v.1 then target else Query.outsideChartSet 1 target
  solve (.some d (Query.rename Sum.inl (.both (patchBase E) (.atom (.neg (.zero v.2)))))) &&
  solve (.all d (Query.rename Sum.inl (.imp (patchBase E) (.imp (.atom (.neg (.zero v.2))) q))))

theorem genericHit (full : Algebra.adjoin K (Set.range x) = ⊤)
    (hu : IsConstructible U) (test : Bool × Formula K (Fin d) → Bool)
    (ok : ∀ b q, test (b,q) = true ↔ chartExpression x q ≠ 0 ∧
      (basicOpen (chartExpression x q) : Set (PrimeSpectrum A)) ⊆ signedImage U b) :
    ∃ v, test v = true := by
  obtain ⟨b,hb,h⟩ : ∃ b, IsConstructible (signedImage U b) ∧ zeroPrime A ∈ signedImage U b := by
    by_cases h : zeroPrime A ∈ U
    · exact ⟨true,hu,h⟩
    · exact ⟨false,hu.compl,h⟩
  obtain ⟨z,hz,hs⟩ := generic_basic hb h
  have onto : Function.Surjective (aeval (R := K) x) := by
    rwa [← AlgHom.range_eq_top,← Algebra.adjoin_range_eq_range_aeval]
  obtain ⟨p,hp⟩ := onto z
  obtain ⟨q,hq⟩ := formula_surj p
  refine ⟨(b,q),(ok b q).mpr ?_⟩
  rw [← expression_aeval,hq,hp]
  exact ⟨hz,hs⟩

def decideGeneric [Encodable K] (test : Bool × Formula K (Fin d) → Bool)
    (hit : ∃ v, test v = true) : {v // test v = true} :=
  let decode := fun i => (Encodable.decode (α := Bool × Formula K (Fin d)) i).getD (false,.coeff 0)
  have onto : Function.Surjective decode := fun v => ⟨Encodable.encode v,by simp only [decode,Encodable.encodek,Option.getD_some]⟩
  certificate decode onto test hit

theorem genericTest_spec {Ω : Type} [Field Ω] [Algebra K Ω]
    (solve : Query K Empty → Bool)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    (E : List (Formula K (Fin d))) (target : Query K (Fin d))
    (point : (Fin d → Ω) → PrimeSpectrum A → Prop)
    (cover : ∀ z, ∃ y, Atlas.Query.holds id (patchBase E) y ∧ point y z)
    (realize : ∀ y, Atlas.Query.holds id (patchBase E) y → ∃ z, point y z)
    (source : ∀ y z, point y z → ∀ q : Formula K (Fin d),
      aeval y (q.poly id) ≠ 0 ↔ z ∈ basicOpen (chartExpression x q))
    (dest : ∀ y z, point y z → (Atlas.Query.holds id target y ↔ z ∈ U))
    (b : Bool) (q : Formula K (Fin d)) :
    genericTest solve E target (b,q) = true ↔ chartExpression x q ≠ 0 ∧
      (basicOpen (chartExpression x q) : Set (PrimeSpectrum A)) ⊆ signedImage U b := by
  have hd (y z) (h : point y z) :
      Atlas.Query.holds id (if b then target else Atlas.Query.outsideChartSet 1 target) y ↔
        z ∈ signedImage U b := by
    cases b
    · exact (Atlas.Query.outsideChartSet_spec id 1 rfl target y).trans (not_congr (dest y z h))
    · exact dest y z h
  rw [genericTest,Bool.and_eq_true_iff,correct,correct]
  simp only [Atlas.Query.holds,Atlas.Query.holds_rename,Test.holds]
  constructor
  · rintro ⟨⟨y,hy,hn⟩,hall⟩
    obtain ⟨z,hz⟩ := realize y hy
    refine ⟨fun e => ((source y z hz q).mp hn) (by rw [e]; exact Ideal.zero_mem _),?_⟩
    intro t ht
    obtain ⟨v,hv,hw⟩ := cover t
    exact (hd v t hw).mp (hall v hv ((source v t hw q).mpr ht))
  · rintro ⟨hne,hsub⟩
    obtain ⟨y,hy,hz⟩ := cover (zeroPrime A)
    refine ⟨⟨y,hy,(source y _ hz q).mpr hne⟩,?_⟩
    intro v hv hn
    obtain ⟨z,hw⟩ := realize v hv
    exact (hd v z hw).mpr (hsub ((source v z hw q).mp hn))

def decideDominance [Encodable K] (σ : A →+* R) (fp : σ.FinitePresentation)
    (full : Algebra.adjoin K (Set.range x) = ⊤)
    (test : Bool × Formula K (Fin d) → Bool)
    (ok : ∀ b q, test (b,q) = true ↔ chartExpression x q ≠ 0 ∧
      (basicOpen (chartExpression x q) : Set (PrimeSpectrum A)) ⊆
        signedImage (Set.range (PrimeSpectrum.comap σ)) b) :
    {b : Bool // b = true ↔ Function.Injective σ} := by
  let hit := decideGeneric test (genericHit x _ full (isConstructible_range_comap fp) test ok)
  refine ⟨hit.val.1,?_⟩
  rw [← generic_image_iff]
  obtain ⟨hn,hs⟩ := (ok hit.val.1 hit.val.2).mp hit.property
  have h : zeroPrime A ∈ signedImage (Set.range (PrimeSpectrum.comap σ)) hit.val.1 :=
    hs (show zeroPrime A ∈ basicOpen (chartExpression x hit.val.2) from hn)
  cases e : hit.val.1 <;> rw [e] at h
  · exact iff_of_false Bool.false_ne_true h
  · exact iff_of_true rfl h

theorem decideDominance_spec [Encodable K] {T : Scheme.{0}} [IsIntegral T]
    (k : Spec (CommRingCat.of A) ⟶ T) [IsOpenImmersion k]
    (σ : A →+* R) (fp : σ.FinitePresentation)
    (full : Algebra.adjoin K (Set.range x) = ⊤)
    (test : Bool × Formula K (Fin d) → Bool)
    (ok : ∀ b q, test (b,q) = true ↔ chartExpression x q ≠ 0 ∧
      (basicOpen (chartExpression x q) : Set (PrimeSpectrum A)) ⊆
        signedImage (Set.range (PrimeSpectrum.comap σ)) b) :
    (decideDominance x σ fp full test ok).val = true ↔
      IsDominant (Spec.map (CommRingCat.ofHom σ) ≫ k) :=
  (decideDominance x σ fp full test ok).property.trans (candidate_dominant_iff k σ).symm

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
