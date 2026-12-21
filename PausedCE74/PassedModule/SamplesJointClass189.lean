import SamplesFibreClass187

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000

abbrev AllFibrePoints189 {K : Type} [Field K] (F : GeometricFamily K) :=
  Σ b : {b // F.valid b}, F.points b.val

theorem HilbertGlobalData.jointClassifier189 {K : Type} [Field K] [NumberField K]
    [Encodable K] [DecidableEq K] (F : GeometricFamily K)
    (U : F.X.OpenCover.{0}) [IsIntegral F.X] [IsSeparated (F.π ≫ F.t)]
    [QuasiCompact (F.π ≫ F.t)] [LocallyOfFiniteType (F.π ≫ F.t)]
    {Y E : Scheme.{0}} [IsIntegral Y] {q : Y ⟶ Spec (.of K)}
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    (H : FineHilbertRepresentation q) (u : E ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ F.π ≫ F.t))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (charts : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertGlobalData (L := L) H u U (F.π ≫ F.t) families r valid orbit D))
    (w : HilbertGlobalData (L := K) H u U (F.π ≫ F.t) families r valid orbit D) :
    ∃ g : F.X ⟶ Y, IsIso g ∧ g ≫ q = F.π ≫ F.t ∧
    ∃ (lift : AllFibrePoints189 F → hilbertChartPoints U (F.π ≫ F.t) K)
      (code : AllFibrePoints189 F → {z : Fin n → K // Query.holds (id : K → K) valid z}),
      (∀ x, (chartImage U (F.π ≫ F.t) (lift x)).val = x.2.val) ∧
      (∀ x, Joint.relation D.2.2.2 (id : K → K) (code x).val (w.param.localCode (lift x))) ∧
      (∀ x, (H.classify _ (w.decode (code x))).val = x.2.val ≫ g) ∧
      Function.Injective (fun x => H.classify _ (w.decode (code x))) ∧
      ∀ j : ℕ, ∀ xs : Fin j → AllFibrePoints189 F, ∀ i k,
        (code (xs i) = code (xs k) ↔ xs i = xs k) ∧
        (H.classify _ (w.decode (code (xs i))) = H.classify _ (w.decode (code (xs k))) ↔
          xs i = xs k) := by
  classical
  let p := F.π ≫ F.t
  have interp : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertChartInterpretation U p q (H.maps U p families) id valid orbit D L) := by
    intro L _ _ _
    obtain ⟨data⟩ := charts L
    obtain ⟨v⟩ := HilbertGlobalData.scoped H u U p families r valid orbit D data
    letI := v.ag
    letI := v.mod
    letI := v.fd
    exact H.realInterp u U p families id valid orbit D v.V v.sections v.encode v.invariant
      v.frame v.localCode v.overlap v.cover v.graph v.dim v.action v.decode v.sound v.realize
  obtain ⟨g,hg,base,iso⟩ := recognize_hilbert_atlas U p q refs (H.maps U p families)
    (H.maps_base U p families) id 1 (fieldDecision decideAtlas α field rep)
    (fun L _ _ _ => fieldDecision_correct (Ω := L) decideAtlas α field rep decideAtlas_correct)
    valid orbit D ok interp
  choose lift code spec using fun b : {b // F.valid b} =>
    HilbertGlobalData.fibreClassifier187 F U b.property H u families r valid orbit D w g hg
  let pack := fun x : AllFibrePoints189 F => code x.1 x.2
  have recover (x : AllFibrePoints189 F) :
      (H.classify _ (w.decode (pack x))).val = x.2.val ≫ g := (spec x.1).2.2.1 x.2
  have inj : Function.Injective (fun x => H.classify _ (w.decode (pack x))) := by
    intro a b h
    have hv : a.2.val ≫ g = b.2.val ≫ g :=
      (recover a).symm.trans ((congrArg Subtype.val h).trans (recover b))
    have he := (cancel_mono g).mp hv
    rcases a with ⟨a,x⟩
    rcases b with ⟨b,y⟩
    change x.val = y.val at he
    have ab : a = b := Subtype.ext (x.property.1.symm.trans
      ((congrArg (fun z => z ≫ F.π) he).trans y.property.1))
    cases ab
    have xy : x = y := Subtype.ext he
    cases xy
    rfl
  have cp : Function.Injective pack := by
    intro x y he
    apply inj
    change H.classify _ (w.decode (pack x)) = H.classify _ (w.decode (pack y))
    rw [he]
  exact ⟨g,iso,base,fun x => lift x.1 x.2,pack,fun x => (spec x.1).1 x.2,
    fun x => (spec x.1).2.1 x.2,recover,inj,fun _ _ _ _ => ⟨cp.eq_iff,inj.eq_iff⟩⟩

#print axioms HilbertGlobalData.jointClassifier189
end Q473Plus.Effect.Payload

