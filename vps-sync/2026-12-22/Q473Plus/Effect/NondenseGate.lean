import Q473Plus.Effect.MapGate

import Q473Plus.Effect.BuildAffineCandidate
import Q473Plus.Effect.OpenChart
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
theorem proper_cut_avoid {L D : Type} [Field L] [CommRing D] [IsDomain D]
    {T : Scheme.{0}} (k : Spec (CommRingCat.of D) ⟶ T) [IsOpenImmersion k]
    (t : T ⟶ Spec (CommRingCat.of L)) (Z : Set T) (u : D) (nz : u ≠ 0)
    (vanish : ∀ x : PrimeSpectrum D, k x ∈ Z → u ∈ x.asIdeal)
    (cover : ∀ y : Spec (CommRingCat.of L) ⟶ T, y ≫ t = 𝟙 _ →
      y (IsLocalRing.closedPoint L) ∈ Z) :
    IsOpen (patchOpen k u) ∧ (patchOpen k u).Nonempty ∧
    ∀ y : Spec (CommRingCat.of L) ⟶ T, y ≫ t = 𝟙 _ →
      y (IsLocalRing.closedPoint L) ∉ patchOpen k u := by
  refine ⟨k.isOpenMap _ (PrimeSpectrum.basicOpen u).isOpen, ?_, ?_⟩
  · let x : PrimeSpectrum D := ⟨⊥, inferInstance⟩
    exact ⟨k x, x, show u ∉ x.asIdeal from fun h => nz (Ideal.mem_bot.mp h), rfl⟩
  · rintro y hy ⟨x,hx,he⟩
    exact (show u ∉ x.asIdeal from hx) (vanish x (he.symm ▸ cover y hy))
#print axioms proper_cut_avoid
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Atlas Atlas.Query Cardinal
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K L Ω R D : Type} [Field K] [Field L] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [CommRing R] [Algebra K R] [CommRing D] [Algebra L D]
    {a : Ranked K} {n m d : ℕ} (C : SeedAtlas a n)

variable [DecidableEq R] [Encodable K]

set_option maxHeartbeats 1200000 in
theorem nondense_equation_safe (large : ℵ₀ < #Ω)
    [Countable L] [LocallyOfFiniteType (a.family.powers.q n ≫ a.family.t)]
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    {T : Scheme.{0}}
    (j : Spec (CommRingCat.of R) ⟶ pullback (a.family.powers.q n ≫ a.family.t) f) [IsOpenImmersion j]
    (φ : C.R →ₐ[K] R) (fst : j ≫ pullback.fst _ f = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ C.chart)
    (k : Spec (CommRingCat.of D) ⟶ T) [IsOpenImmersion k] (σ : D →+* R)
    [IsDominant (Spec.map (CommRingCat.ofHom σ) ≫ k)] (t : T ⟶ Spec (CommRingCat.of L))
    (compat : (Spec.map (CommRingCat.ofHom σ) ≫ k) ≫ t = j ≫ pullback.snd _ f)
    (r : Fin m → R) (full : Algebra.adjoin K (Set.range r) = ⊤)
    (E : List (Formula K (Fin m))) (rel : relations r E)
    [IsDomain D] (Z : Set T) (u : D) (nz : u ≠ 0)
    (vanish : ∀ x : PrimeSpectrum D, k x ∈ Z → u ∈ x.asIdeal)
    (cover : ∀ y : Spec (CommRingCat.of L) ⟶ T, y ≫ t = 𝟙 _ →
      y (IsLocalRing.closedPoint L) ∈ Z) :
    let π := a.family.powers.q n ≫ a.family.t
    LocallyOfFiniteType π ∧ C.chart ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K C.R)) ∧
    ∃ U : Set ↥(a.family.powers.W n), IsOpen U ∧ U.Nonempty ∧
      (∀ (y : Fin C.m → Ω) z, chartPoint C y z →
        (Atlas.Query.holds id (buildAffineCandidate C φ σ r full E (0 : L) u (Fin.elim0 : Fin 0 → D) (0, [([], [(1,1)])])) y ↔ z ∈ U)) ∧
      ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
        z ≫ π = 𝟙 _ → z (IsLocalRing.closedPoint K) ∉ U := by
  apply buildAffineCandidate_safe C large base f j φ fst k σ t compat r full E rel
  simpa [evaluateRing, Q473Plus.Effect.Payload.value] using proper_cut_avoid k t Z u nz vanish cover
#print axioms nondense_equation_safe
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags


namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas Cardinal
variable {L Ω R D : Type} [Field L] [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
    [Countable L] [CommRing R] [Algebra L R] [DecidableEq R]
    [CommRing D] [Algebra L D] [IsDomain D] {d p : ℕ}
theorem mapGate_compatible (large : ℵ₀ < #Ω) (solve : Query L Empty → Bool)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    {T : Scheme.{0}} [IsIntegral T]
    (k : Spec (CommRingCat.of D) ⟶ T) [IsOpenImmersion k]
    (x : Fin d → D) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (E : List (Formula L (Fin d))) (source : relations x E)
    (r : Fin p → R) (span : Algebra.adjoin L (Set.range r) = ⊤)
    (F : List (Formula L (Fin p))) (rel : relations r F)
    (G : Fin d → Formula L (Fin p)) (q : Formula L (Fin d))
    (accepted : mapGate solve E r F G q = true)
    {U : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of L))
    (j : Spec (CommRingCat.of R) ⟶ U) (g : U ⟶ Spec (CommRingCat.of L))
    (kt : k ≫ t = Spec.map (CommRingCat.ofHom (algebraMap L D)))
    (jg : j ≫ g = Spec.map (CommRingCat.ofHom (algebraMap L R))) :
    ∃ σ : D →ₐ[L] R, (∀ i, σ (x i) = chartExpression r (G i)) ∧
      IsDominant (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ k) ∧
      (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ k) ≫ t = j ≫ g := by
  obtain ⟨σ,hg,dom⟩ := (mapGate_iff large solve correct k x full E source r span F rel G).mp ⟨q,accepted⟩
  refine ⟨σ,hg,dom,?_⟩
  rw [Category.assoc,kt,jg,← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext σ.commutes)
#print axioms mapGate_compatible
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags


namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Atlas Atlas.Query Cardinal
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K L Ω R D : Type} [Field K] [Field L] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [CommRing R] [Algebra K R] [CommRing D] [Algebra L D]
    {a : Ranked K} {n m d : ℕ} (C : SeedAtlas a n)

variable [DecidableEq R] [Encodable K]

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 3000 in
theorem nondense_gate_safe [Algebra L Ω] [Algebra L R] [Countable L] [IsDomain D] {p : ℕ}
    (large : ℵ₀ < #Ω) (solve : Query L Empty → Bool)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    [LocallyOfFiniteType (a.family.powers.q n ≫ a.family.t)]
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    {T : Scheme.{0}} [IsIntegral T]
    (j : Spec (CommRingCat.of R) ⟶ pullback (a.family.powers.q n ≫ a.family.t) f) [IsOpenImmersion j]
    (φ : C.R →ₐ[K] R) (fst : j ≫ pullback.fst _ f = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ C.chart)
    (k : Spec (CommRingCat.of D) ⟶ T) [IsOpenImmersion k]
    (x : Fin d → D) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (E : List (Formula L (Fin d))) (source : relations x E)
    (r : Fin p → R) (span : Algebra.adjoin L (Set.range r) = ⊤)
    (F : List (Formula L (Fin p))) (rel : relations r F)
    (G : Fin d → Formula L (Fin p)) (q : Formula L (Fin d))
    (accepted : mapGate solve E r F G q = true)
    (t : T ⟶ Spec (CommRingCat.of L))
    (kt : k ≫ t = Spec.map (CommRingCat.ofHom (algebraMap L D)))
    (jg : j ≫ pullback.snd _ f = Spec.map (CommRingCat.ofHom (algebraMap L R)))
    (b : Fin m → R) (gen : Algebra.adjoin K (Set.range b) = ⊤)
    (B : List (Formula K (Fin m))) (rels : relations b B)
    (Z : Set T) (u : D) (nz : u ≠ 0)
    (vanish : ∀ x : PrimeSpectrum D, k x ∈ Z → u ∈ x.asIdeal)
    (cover : ∀ y : Spec (CommRingCat.of L) ⟶ T, y ≫ t = 𝟙 _ →
      y (IsLocalRing.closedPoint L) ∈ Z) :
    ∃ σ : D →ₐ[L] R, (∀ i, σ (x i) = chartExpression r (G i)) ∧
      IsDominant (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ k) ∧
      (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ k) ≫ t = j ≫ pullback.snd _ f ∧
      let π := a.family.powers.q n ≫ a.family.t
      LocallyOfFiniteType π ∧ C.chart ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K C.R)) ∧
      ∃ U : Set ↥(a.family.powers.W n), IsOpen U ∧ U.Nonempty ∧
        (∀ (y : Fin C.m → Ω) z, chartPoint C y z →
          (Atlas.Query.holds id (buildAffineCandidate C φ σ.toRingHom b gen B (0 : L) u
            (Fin.elim0 : Fin 0 → D) (0, [([], [(1,1)])])) y ↔ z ∈ U)) ∧
        ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
          z ≫ π = 𝟙 _ → z (IsLocalRing.closedPoint K) ∉ U := by
  obtain ⟨σ,hg,dom,compat⟩ := mapGate_compatible large solve correct k x full E source
    r span F rel G q accepted t j (pullback.snd _ f) kt jg
  exact ⟨σ,hg,dom,compat,nondense_equation_safe C large base f j φ fst k σ.toRingHom t compat
    b gen B rels Z u nz vanish cover⟩
#print axioms nondense_gate_safe
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
