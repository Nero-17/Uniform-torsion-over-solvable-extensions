import SamplesPolarWords214
import SamplesPolarTransport215

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000

theorem polarMatrixWords216 {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Encodable K] [DecidableEq K] (F : GeometricFamily K)
    (U : F.X.OpenCover.{0}) [IsIntegral F.X] [IsSeparated (F.π ≫ F.t)]
    [QuasiCompact (F.π ≫ F.t)] [LocallyOfFiniteType (F.π ≫ F.t)]
    {Y E : Scheme.{0}} [IsIntegral Y] {q : Y ⟶ Spec (.of K)}
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    (H : FineHilbertRepresentation q) (u : E ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ F.π ≫ F.t))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    [Encodable (PresentationCode K n)] (fallback D : PresentationCode K n)
    (geometry : ∀ (M : Type) [Field M] [IsAlgClosed M] [Algebra K M],
      Nonempty (HilbertPolarGeometry (L := M) H u U (F.π ≫ F.t) families r valid orbit D))
    (L : Type) [Field L] [IsAlgClosed L] [Algebra K L]
    (source : ∀ z x, Joint.relation D.2.2.2 (id : K → K) (z : Fin n → L) x →
      Query.holds (id : K → K) valid z)
    (target : ∀ z x, Joint.relation D.2.2.2 (id : K → K) (z : Fin n → L) x →
      D.2.2.1.holds (id : K → K) x)
    (full : ∀ z : Fin n → L, Query.holds (id : K → K) valid z →
      ∃ x, Joint.relation D.2.2.2 (id : K → K) z x)
    (single : ∀ z x y, Joint.relation D.2.2.2 (id : K → K) (z : Fin n → L) x →
      Joint.relation D.2.2.2 (id : K → K) z y → x = y)
    (transport : ∀ z t x, Joint.relation D.2.2.2 (id : K → K) (z : Fin n → L) x →
      Query.holds (id : K → K) orbit (Sum.elim z t) →
      Joint.relation D.2.2.2 (id : K → K) t x)
    (fiber : ∀ z t x, Joint.relation D.2.2.2 (id : K → K) (z : Fin n → L) x →
      Joint.relation D.2.2.2 (id : K → K) t x →
      Query.holds (id : K → K) orbit (Sum.elim z t)) :
    ∃ i, i ≤ Encodable.encode D ∧
      scanOrbit1113 (fieldDecision decideAtlas α field rep) 1 valid orbit
        (decodeAtlas1113 fallback) (Encodable.encode D + 1) = Option.some i ∧
      ∃ g : F.X ⟶ Y, (∀ j, U.f j ≫ g = H.maps U (F.π ≫ F.t) families j) ∧
        g ≫ q = F.π ≫ F.t ∧ IsIso g ∧
      ∀ (M : Type) [Field M] [IsAlgClosed M] [Algebra K M],
      ∀ polar : HilbertPolarGeometry (L := M) H u U (F.π ≫ F.t) families r valid orbit D,
      let C := decodeAtlas1113 fallback i
      ∃ (point : AllFibrePoints189 F ↪ markedPoints (F.π ≫ F.t) M)
        (w : HilbertChartInterpretation U (F.π ≫ F.t) q
          (H.maps U (F.π ≫ F.t) families) id valid orbit C M)
        (code : AllFibrePoints189 F → Fin n → M),
        (∀ x, (point x).val = Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ x.2.val) ∧
        (∀ x, Joint.relation C.2.2.2 (id : K → K) (code x) (w.encode (point x))) ∧
        ∀ j : ℕ, ∀ xs ys : Fin j → AllFibrePoints189 F, ∀ zs ts : Fin j → Fin n → M,
          (∀ a, Joint.relation C.2.2.2 (id : K → K) (zs a) (w.encode (point (xs a)))) →
          (∀ a, Joint.relation C.2.2.2 (id : K → K) (ts a) (w.encode (point (ys a)))) →
          (xs = ys ↔ ∃ B E' : Fin j → Matrix (Fin r) (Fin r) M,
            ∀ a, B a * E' a = 1 ∧ E' a * B a = 1 ∧
              Query.holds (id : K → K) valid (zs a) ∧ Query.holds (id : K → K) valid (ts a) ∧
              hilbertPush (fun v => (B a).mulVec v) (polar.read (zs a)) = polar.read (ts a)) := by
  obtain ⟨i,bound,hit,g,hg,base,iso,words⟩ :=
    polarUniformWords214 F U refs H u families α field rep r valid orbit fallback D geometry L
      source target full single transport fiber
  refine ⟨i,bound,hit,g,hg,base,iso,?_⟩
  intro M _ _ _ polar
  obtain ⟨point,w,code,hp,rel,_,test⟩ := words M
  refine ⟨point,w,code,hp,rel,?_⟩
  intro j xs ys zs ts hz ht
  exact (test j xs ys zs ts hz ht).symm.trans
    (HilbertPolarGeometry.wordTransport215 H u U (F.π ≫ F.t) families r valid orbit D polar j zs ts)

#print axioms polarMatrixWords216
end Q473Plus.Effect.Payload
