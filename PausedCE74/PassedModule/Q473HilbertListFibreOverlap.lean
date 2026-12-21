import Q473HilbertListFibreUniversal
import Q473HilbertGlobalFibre
import Q473HilbertFibreUniversal
import Q473HilbertFibrePresentation
import Q473HilbertPullClass
import SearchRootCoordinates
import Q473HilbertSinglePresentation
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof Q473Plus.Effect.FiniteProof.Extend19

open UniformBombieriLang.BirationalTypes
open GeometricFamily GeometricFamily.Ranked Degree GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000
theorem hilbert_list_fibre_overlap473 {K J : Type} [Field K] [NumberField K]
    [DecidableEq K] [Encodable K] [Algebra K ℂ] {n d : ℕ} [Encodable (J × Fin d → K)]
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    (table : ℕ → List ℚ) (a : Fin d → K)
    (E U : List (EquationCode J))
    (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (code : (J × Fin d → K) → PresentationCode K n)
    (z : coefficientFibre {F | ∃ s ∈ E, decodeEquation (chartAtoms α table) s = F} d a)
    (opened : ∀ s ∈ U, ¬ ∀ i : Fin d, MvPolynomial.aeval (Sum.elim a z.val)
      ((universalResidue d (decodeEquation (chartAtoms α table) s)).coeff i.val) = 0)
    (classifies : Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code z.val))
      (Empty.elim : Empty → ℂ))
    {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (Ucover : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (Ucover.f i ≫ p))
    (ambient : ℕ)
    (charts : ∀ x, runFieldChart α table d a E U [x] = true →
      Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code x))
        (Empty.elim : Empty → ℂ) →
      ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
        Nonempty (HilbertEmbeddedCones (L := L) H u Ucover p families ambient valid orbit (code x))) :
    let test := fun ys => chartOrbitHit α table a E U ys valid orbit code
      (fieldDecision decideAtlas α field rep)
    ∀ (xs : List (J × Fin d → K)), test xs = true → ∃ i ≤ Encodable.encode xs, (∀ j < i, hilbertListTest473 test j = false) ∧
      ∃ ys : List (J × Fin d → K), (Encodable.decode i : Option (List (J × Fin d → K))) = some ys ∧
        test ys = true ∧
        ∃ x ∈ ys, runFieldChart α table d a E U [x] = true ∧
          (∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
            Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code x))
              (Empty.elim : Empty → L)) ∧
          ∃! g : X ⟶ Y, (∀ t, Ucover.f t ≫ g = H.maps Ucover p families t) ∧ IsIso g ∧
            ∃ hp : g ≫ q = p, ∃ A : H.Family p,
              A = H.pullClass473 ((H.classify q).symm ⟨𝟙 Y, Category.id_comp q⟩) g hp ∧
              (∀ t, H.pullClass473 A (Ucover.f t) rfl = families t) ∧
              (∀ B : H.Family p, (∀ t, H.pullClass473 B (Ucover.f t) rfl = families t) → B = A) ∧
              (∀ (L : Type) [Field L] [Algebra K L] (w : hilbertChartPoints Ucover p L),
                (H.classify _ (H.fibre A (chartImage Ucover p w))).val =
                  (chartImage Ucover p w).val ≫ g) ∧
              ∀ (T : Scheme.{0}) (i j : Ucover.I₀) (v : T ⟶ Ucover.X i) (w : T ⟶ Ucover.X j)
                (e : v ≫ Ucover.f i = w ≫ Ucover.f j),
                H.pullClass473 (families i) v rfl =
                  H.pullClass473 (families j) w
                    (by rw [← Category.assoc, ← e, Category.assoc] :
                      w ≫ Ucover.f j ≫ p = v ≫ Ucover.f i ≫ p) := by
  intro test xs accepted
  obtain ⟨i, bound, first, ys, decoded, hit, witness, hz, chart, sem, g, ⟨hg, hp, iso, uni⟩, _⟩ :=
    hilbert_list_fibre_universal473 α field rep table a E U valid orbit code z opened classifies
      Ucover p q refs H u families ambient charts xs accepted
  obtain ⟨res, unique⟩ := uni hp
  refine ⟨i, bound, first, ys, decoded, hit, witness, hz, chart, sem, g,
    ⟨hg, iso, hp, _, rfl, res, unique, ?_, ?_⟩, ?_⟩
  · intro L _ _ w
    rw [H.naturality, H.pullClass473_val, Equiv.apply_symm_apply]
    exact congrArg (fun f : X ⟶ Y => (chartImage Ucover p w).val ≫ f) (Category.comp_id g)
  · intro T j k v w e
    apply (H.classify _).injective
    apply Subtype.ext
    rw [H.pullClass473_val, H.pullClass473_val]
    change v ≫ H.maps Ucover p families j = w ≫ H.maps Ucover p families k
    rw [← hg j, ← hg k, ← Category.assoc, e, Category.assoc]
  · intro h hh
    apply Ucover.hom_ext
    intro j
    exact (hh.1 j).trans (hg j).symm
end Q473Plus.Effect.Payload
