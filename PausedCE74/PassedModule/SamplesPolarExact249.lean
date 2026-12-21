import SamplesPolarChartSafe245
import SamplesPolarEmitRoots248

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags Q473Plus.Effect.Machine
set_option maxHeartbeats 7500000

theorem polarExact249 {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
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
        ∀ (Label : Type) [DecidableEq Label] [Encodable Label],
        ∀ (p r' : ℕ),
        let solve := fieldDecision decideAtlas α field rep
        ∀ (chart : Label → Query K (Fin r' ⊕ Fin p)) (β : Type)
          (label : β → Label) (relation : β → β → Prop) (wf : WellFounded relation)
          (node : Option (Fin N) → β),
        let tag := fun i => label (node i)
        (∀ i : Option (Fin N), ∀ b, (s.actualLabels h (some i)).family.valid b →
          ∃ (x : Fin p → M) (v : (s.actualLabels h (some i)).family.points b → Fin r' → M),
            Function.Injective v ∧ ∀ y, Atlas.Query.holds (id : K → K) (chart (tag i)) (Sum.elim (v y) x)) →
        let parse := parseCode (chartCheck (1 : K) solve chart)
        ∀ (instructions : β → Instruction Label) (tickets : β → ℕ),
        ∀ yes : ∀ x, chartCheck (1 : K) solve chart (label x) (instructions x) (tickets x) = true,
        ∀ children : ∀ x c, c ∈ (plans (instructions x)).flatMap support →
          ∃ y, relation y x ∧ label y = c,
        let trees := polarEmitRoots248 solve chart label relation wf instructions tickets yes children node
        let cost := fun i => (Q473Plus.Effect.FiniteProof.bound (readPlans parse) (tag i) (trees i)).val
        let B := Finset.univ.sup cost
        ∀ b, d.family.valid b →
          (∃ k ≤ N, (∀ z : Spec (CommRingCat.of K) ⟶ d.family.powers.W k,
            z ≫ d.family.powers.q k = b → z (IsLocalRing.closedPoint K) ∉ s.V k) ∧
            ∀ j < k, ∃ z : Spec (CommRingCat.of K) ⟶ d.family.powers.W j,
              z ≫ d.family.powers.q j = b ∧ z (IsLocalRing.closedPoint K) ∈ s.V j) ∧
          Finite (d.family.points b) ∧ Nat.card (d.family.points b) ≤ B ∧
          ∀ l : ℕ, Nat.card (Fin l → d.family.points b) ≤ B ^ l := by
  obtain ⟨i,bound,hit,g,hg,base,iso,words⟩ :=
    polarChartSafe245 d U refs H u families α field rep r valid orbit fallback D geometry L
      source target full single transport fiber
  refine ⟨i,bound,hit,g,hg,base,iso,?_⟩
  intro M _ _ _ polar
  obtain ⟨point,w,code,hp,rel,stage⟩ := words M polar
  refine ⟨point,w,code,hp,rel,?_⟩
  intro N s h avoid Label _ _ p r' solve chart β label relation wf node tag coordinates parse
  intro instructions tickets yes children trees
  exact stage s h avoid Label p r' solve
    (fieldDecision_correct (Ω := M) decideAtlas α field rep decideAtlas_correct)
    chart tag coordinates trees

#print axioms polarExact249
end Q473Plus.Effect.Payload
