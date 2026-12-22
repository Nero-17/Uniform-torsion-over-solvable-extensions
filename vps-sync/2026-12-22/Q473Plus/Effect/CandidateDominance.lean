import Q473Plus.Effect.AffineRelations
import Q473Plus.Effect.RelationDecision
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry MvPolynomial Atlas
variable {T : Scheme.{0}} [IsIntegral T] {A R L : Type} [CommRing A] [IsDomain A] [CommRing R]
  (k : Spec (CommRingCat.of A) ⟶ T) [IsOpenImmersion k] (σ : A →+* R)

theorem candidate_dominant_iff :
    IsDominant (Spec.map (CommRingCat.ofHom σ) ≫ k) ↔ Function.Injective σ := by
  have hk : IsDominant k := by
    rw [isDominant_iff,DenseRange]
    exact k.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  have hs : IsDominant (Spec.map (CommRingCat.ofHom σ)) ↔ Function.Injective σ := by
    rw [isDominant_iff]
    change DenseRange (PrimeSpectrum.comap σ) ↔ _
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      nilradical_eq_zero,RingHom.injective_iff_ker_eq_bot]
    exact le_bot_iff
  exact ⟨fun h => hs.mp (IsDominant.of_comp_of_isOpenImmersion _ k),
    fun h => by have := hs.mpr h; infer_instance⟩

variable [Field L] [Algebra L A] {d m : ℕ}

theorem candidate_relation_iff (x : Fin d → A) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (E : List (Formula L (Fin d))) (rel : relations x E) :
    IsDominant (Spec.map (CommRingCat.ofHom σ) ≫ k) ↔
      RingHom.ker (σ.comp (aeval (R := L) x).toRingHom) ≤
        Ideal.span ((fun p : Formula L (Fin d) => p.poly id) '' {p | p ∈ E}) := by
  rw [candidate_dominant_iff,← show RingHom.ker (aeval (R := L) x).toRingHom = _ from rel]
  constructor
  · intro h p hp
    exact RingHom.mem_ker.mpr (h ((RingHom.mem_ker.mp hp).trans (map_zero σ).symm))
  · intro h
    rw [RingHom.injective_iff_ker_eq_bot,← le_bot_iff]
    intro b hb
    rw [Algebra.adjoin_range_eq_range_aeval] at full
    obtain ⟨p,rfl⟩ : b ∈ (aeval (R := L) x).range := by rw [full]; trivial
    exact RingHom.mem_ker.mp (h (show p ∈ RingHom.ker (σ.comp (aeval (R := L) x).toRingHom) from hb))

theorem candidate_elimination_iff [Algebra L R]
    (x : Fin d → A) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (E : List (Formula L (Fin d))) (rel : relations x E)
    (r : Fin m → R) (F : List (Formula L (Fin m))) (source : relations r F)
    (compat : ∀ b : L, σ (algebraMap L A b) = algebraMap L R b)
    (g : Fin d → MvPolynomial (Fin m) L) (image : ∀ i, aeval r (g i) = σ (x i))
    (G : Finset (MvPolynomial (Fin d) L))
    (eliminate : Ideal.comap (aeval g).toRingHom
      (Ideal.span ((fun p : Formula L (Fin m) => p.poly id) '' {p | p ∈ F})) =
        Ideal.span (↑G : Set (MvPolynomial (Fin d) L))) :
    IsDominant (Spec.map (CommRingCat.ofHom σ) ≫ k) ↔
      ∀ p ∈ G, p ∈ Ideal.span ((fun q : Formula L (Fin d) => q.poly id) '' {q | q ∈ E}) := by
  let φ : A →ₐ[L] R := ⟨σ,compat⟩
  have h : (aeval (R := L) r).comp (aeval g) = φ.comp (aeval x) := by
    ext i
    exact (by simpa [φ] using image i)
  have contraction : RingHom.ker (σ.comp (aeval (R := L) x).toRingHom) =
      Ideal.span (↑G : Set (MvPolynomial (Fin d) L)) := by
    rw [← eliminate,← show RingHom.ker (aeval (R := L) r).toRingHom = _ from source]
    change RingHom.ker (φ.comp (aeval x)).toRingHom = _
    rw [← h]
    rfl
  rw [candidate_relation_iff k σ x full E rel, contraction, Ideal.span_le]
  rfl

variable {S : Type} [Field S] [Algebra L S] [Encodable L] [DecidableEq L]

def dominanceCheck (x : Fin d → S) (E : List (Formula L (Fin d))) (rel : relations x E)
    (G : List (Formula L (Fin d))) : Bool :=
  G.all fun p => (relationDecision x E rel p).val

theorem dominanceCheck_spec (j : A →ₐ[L] S) (inj : Function.Injective j)
    (x : Fin d → A) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (E : List (Formula L (Fin d))) (rel : relations x E)
    (G : List (Formula L (Fin d)))
    (eliminate : RingHom.ker (σ.comp (aeval (R := L) x).toRingHom) =
      Ideal.span ((fun p : Formula L (Fin d) => p.poly id) '' {p | p ∈ G})) :
    dominanceCheck (j ∘ x) E ((map_relations j inj x E).mpr rel) G = true ↔
    IsDominant (Spec.map (CommRingCat.ofHom σ) ≫ k) := by
  rw [dominanceCheck,List.all_eq_true,candidate_relation_iff k σ x full E rel,eliminate,
    Ideal.span_le]
  have test := relationDecision_correct (j ∘ x) E ((map_relations j inj x E).mpr rel)
  constructor
  · intro h
    rintro _ ⟨p,hp,rfl⟩
    exact (test p).mp (h p hp)
  · intro h p hp
    exact (test p).mpr (h ⟨p,hp,rfl⟩)

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
