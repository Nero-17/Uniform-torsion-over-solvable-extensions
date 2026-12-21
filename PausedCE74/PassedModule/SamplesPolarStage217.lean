import SamplesPolarMatrix216
import SamplesAllTuples109

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags Q473Plus.Effect.Machine
set_option maxHeartbeats 7500000

theorem polarFibreStage217 {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Encodable K] [DecidableEq K] (d : Ranked K)
    (U : d.family.X.OpenCover.{0}) [IsIntegral d.family.X] [IsSeparated (d.family.π ≫ d.family.t)]
    [QuasiCompact (d.family.π ≫ d.family.t)] [LocallyOfFiniteType (d.family.π ≫ d.family.t)]
    {Y E : Scheme.{0}} [IsIntegral Y] {q : Y ⟶ Spec (.of K)}
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    (H : FineHilbertRepresentation q) (u : E ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ d.family.π ≫ d.family.t))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    [Encodable (PresentationCode K n)] (fallback D : PresentationCode K n)
    (geometry : ∀ (M : Type) [Field M] [IsAlgClosed M] [Algebra K M],
      Nonempty (HilbertPolarGeometry (L := M) H u U (d.family.π ≫ d.family.t) families r valid orbit D))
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
      ∃ g : d.family.X ⟶ Y, (∀ j, U.f j ≫ g = H.maps U (d.family.π ≫ d.family.t) families j) ∧
        g ≫ q = d.family.π ≫ d.family.t ∧ IsIso g ∧
      ∀ (M : Type) [Field M] [IsAlgClosed M] [Algebra K M],
      ∀ polar : HilbertPolarGeometry (L := M) H u U (d.family.π ≫ d.family.t) families r valid orbit D,
      let C := decodeAtlas1113 fallback i
      ∃ (point : AllFibrePoints189 d.family ↪ markedPoints (d.family.π ≫ d.family.t) M)
        (w : HilbertChartInterpretation U (d.family.π ≫ d.family.t) q
          (H.maps U (d.family.π ≫ d.family.t) families) id valid orbit C M)
        (code : AllFibrePoints189 d.family → Fin n → M),
        (∀ x, (point x).val = Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ x.2.val) ∧
        (∀ x, Joint.relation C.2.2.2 (id : K → K) (code x) (w.encode (point x))) ∧
        ∀ {N : ℕ} (s : Stage d N) (h : s.Valid),
        (∀ z : Spec (CommRingCat.of K) ⟶ d.family.powers.W N,
          z ≫ d.family.powers.q N ≫ d.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ s.V N) →
        ∀ cost : Option (Fin N) → ℕ,
        (∀ j k, (s.actualLabels h (some j)).family.occurs k → k ≤ cost j) →
        ∀ b, ∀ hb : d.family.valid b,
        ∃ m : ℕ, ∃ e : Fin m ≃ d.family.points b,
          m ≤ max (cost none) (Finset.univ.sup (fun j : Fin N => cost (some j))) ∧
          (Finset.univ.sup (fun j : Fin N => cost (some j)) < m →
            (d.family.powers.basePart s.V).valid b ∧ m ≤ cost none ∧
            ∀ j ≤ N, ∀ l, ∀ v : Fin l → d.family.points b, ∀ ρ : Fin j → Fin l,
              ¬ d.family.powers.good s.V e.toEmbedding
                (List.ofFn (fun a => (e.symm (v (ρ a))).val)).reverse) ∧
          ∀ j : ℕ, ∀ v t : Fin j → d.family.points b, ∀ zs ts : Fin j → Fin n → M,
            (∀ a, Joint.relation C.2.2.2 (id : K → K) (zs a)
              (w.encode (point ⟨⟨b,hb⟩,v a⟩))) →
            (∀ a, Joint.relation C.2.2.2 (id : K → K) (ts a)
              (w.encode (point ⟨⟨b,hb⟩,t a⟩))) →
            ((fun a => e.symm (v a)) = (fun a => e.symm (t a)) ↔
              ∃ B E' : Fin j → Matrix (Fin r) (Fin r) M,
                ∀ a, B a * E' a = 1 ∧ E' a * B a = 1 ∧
                  Query.holds (id : K → K) valid (zs a) ∧ Query.holds (id : K → K) valid (ts a) ∧
                  hilbertPush (fun v => (B a).mulVec v) (polar.read (zs a)) = polar.read (ts a)) := by
  obtain ⟨i,bound,hit,g,hg,base,iso,words⟩ :=
    polarMatrixWords216 d.family U refs H u families α field rep r valid orbit fallback D geometry L
      source target full single transport fiber
  refine ⟨i,bound,hit,g,hg,base,iso,?_⟩
  intro M _ _ _ polar
  obtain ⟨point,w,code,hp,rel,test⟩ := words M polar
  refine ⟨point,w,code,hp,rel,?_⟩
  intro N s h avoid cost cap b hb
  obtain ⟨m,e,small,large⟩ := Q473Plus.Effect.FiniteProof.allTuples109 s h avoid cost cap hb
  refine ⟨m,e,small,?_,?_⟩
  · intro gt
    obtain ⟨basePart,bot,bad⟩ := large gt
    exact ⟨basePart,bot,fun j hj l v ρ => (bad j hj (fun a => v (ρ a))).2⟩
  · intro j v t zs ts hz ht
    let pack : d.family.points b → AllFibrePoints189 d.family := fun x => ⟨⟨b,hb⟩,x⟩
    have inj : Function.Injective pack := by
      intro x y he
      dsimp only [pack] at he
      exact eq_of_heq (Sigma.mk.inj he).2
    refine Iff.trans ?_ (test j (pack ∘ v) (pack ∘ t) zs ts hz ht)
    constructor
    · intro he
      funext a
      exact congrArg pack (e.symm.injective (congrFun he a))
    · intro he
      funext a
      exact congrArg e.symm (inj (congrFun he a))

#print axioms polarFibreStage217
end Q473Plus.Effect.Payload
