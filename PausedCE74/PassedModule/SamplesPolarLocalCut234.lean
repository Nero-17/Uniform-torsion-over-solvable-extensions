import SamplesPolarFirstWord231

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags Q473Plus.Effect.Machine
set_option maxHeartbeats 7500000

theorem polarLocalCut234 {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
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
        (∀ (j : Option (Fin N)) k, (s.actualLabels h (some j)).family.occurs k → k ≤ cost j) →
        ∀ b, ∀ hb : d.family.valid b,
        ∃ m : ℕ, ∃ e : Fin m ≃ d.family.points b,
          m ≤ max (cost none) (Finset.univ.sup (fun j : Fin N => cost (some j))) ∧
          (cost none < m → ∀ k ≤ N, (∀ j : Fin N, j.val < k → cost (some j) < m) →
            ∃ v : Fin k → d.family.points b, d.family.powers.good s.V e.toEmbedding
              (List.ofFn (fun a => (e.symm (v a)).val)).reverse) ∧
          (cost none < m → ∃ j : Fin N, m ≤ cost (some j) ∧
            (∀ i : Fin N, i.val < j.val → cost (some i) < m) ∧
            ∃ v : Fin j.val → d.family.points b, d.family.powers.good s.V e.toEmbedding
              (List.ofFn (fun a => (e.symm (v a)).val)).reverse) ∧
          (cost none < m → ∃ j : Fin N, m ≤ cost (some j) ∧
            (∀ i : Fin N, i.val < j.val → cost (some i) < m) ∧
            ∃ f : Fin j.val → Fin m, d.family.powers.good s.V e.toEmbedding
              (List.ofFn (fun a => (f a).val)).reverse) ∧
          (∀ k ≤ N, (∀ z : Spec (CommRingCat.of K) ⟶ d.family.powers.W k,
              z ≫ d.family.powers.q k = b → z (IsLocalRing.closedPoint K) ∉ s.V k) →
            m ≤ max (cost none)
              ((Finset.univ.filter (fun j : Fin N => j.val < k)).sup (fun j => cost (some j)))) ∧
          ∀ j l : ℕ, ∀ v : Fin l → d.family.points b, ∀ ρ τ : Fin j → Fin l,
            let zs := fun a => code ⟨⟨b,hb⟩,v (ρ a)⟩
            let ts := fun a => code ⟨⟨b,hb⟩,v (τ a)⟩
            ((List.ofFn (fun a => (e.symm (v (ρ a))).val)).reverse =
              (List.ofFn (fun a => (e.symm (v (τ a))).val)).reverse ↔
              ∃ B E' : Fin j → Matrix (Fin r) (Fin r) M,
                ∀ a, B a * E' a = 1 ∧ E' a * B a = 1 ∧
                  Query.holds (id : K → K) valid (zs a) ∧ Query.holds (id : K → K) valid (ts a) ∧
                  hilbertPush (fun v => (B a).mulVec v) (polar.read (zs a)) = polar.read (ts a)) := by
  obtain ⟨i,bound,hit,g,hg,base,iso,words⟩ :=
    polarFirstWord231 d U refs H u families α field rep r valid orbit fallback D geometry L
      source target full single transport fiber
  refine ⟨i,bound,hit,g,hg,base,iso,?_⟩
  intro M _ _ _ polar
  obtain ⟨point,w,code,hp,rel,stage⟩ := words M polar
  refine ⟨point,w,code,hp,rel,?_⟩
  intro N s h avoid cost cap b hb
  obtain ⟨m,e,boundM,build,firstLayer,numbered,test⟩ := stage s h avoid cost cap b hb
  refine ⟨m,e,boundM,build,firstLayer,numbered,?_,test⟩
  intro k hk cut
  apply le_of_not_gt
  intro above
  obtain ⟨v,hv⟩ := build (lt_of_le_of_lt (le_max_left _ _) above) k hk
    (fun j hj => lt_of_le_of_lt ((Finset.le_sup (f := fun i : Fin N => cost (some i))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩)).trans (le_max_right _ _)) above)
  let xs := (List.ofFn (fun a => (e.symm (v a)).val)).reverse
  have len : xs.length = k := by simp [xs]
  have localCut : ∀ z : Spec (CommRingCat.of K) ⟶ d.family.powers.W xs.length,
      z ≫ d.family.powers.q xs.length = b → z (IsLocalRing.closedPoint K) ∉ s.V xs.length := by
    rw [len]
    exact cut
  obtain ⟨ok,hitV⟩ := hv
  exact localCut (d.family.powers.tuple e.toEmbedding xs ok).val
    (d.family.powers.tuple e.toEmbedding xs ok).property hitV

#print axioms polarLocalCut234
end Q473Plus.Effect.Payload
