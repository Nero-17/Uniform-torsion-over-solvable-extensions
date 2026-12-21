import SamplesMarkedReflect195

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000

theorem HilbertGlobalData.geometricClassifier196 {K : Type} [Field K] [NumberField K]
    [Encodable K] [DecidableEq K] (L : Type) [Field L] [IsAlgClosed L] [Algebra K L] (F : GeometricFamily K)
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
    :
    ∃ g : F.X ⟶ Y, IsIso g ∧ g ≫ q = F.π ≫ F.t ∧
    ∃ (w : HilbertGlobalData (L := L) H u U (F.π ≫ F.t) families r valid orbit D)
      (lift : AllFibrePoints189 F → hilbertChartPoints U (F.π ≫ F.t) L)
      (code : AllFibrePoints189 F → {z : Fin n → L // Query.holds (id : K → K) valid z}),
      (∀ x, Joint.relation D.2.2.2 (id : K → K) (code x).val (w.param.localCode (lift x))) ∧
      (∀ x, (H.classify _ (w.decode (code x))).val =
        Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ x.2.val ≫ g) ∧
      (∀ x, ∃! y : markedPoints q K, Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ y.val =
        (H.classify _ (w.decode (code x))).val) ∧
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
  obtain ⟨w⟩ := charts L
  obtain ⟨code,_,relation,sound,_⟩ := HilbertGlobalData.orderedClassifier185 H u U p
    families r valid orbit D w
  let f := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have self : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (.of K)) := by
    have eq : CommRingCat.ofHom (algebraMap K K) = 𝟙 (CommRingCat.of K) := by
      ext x
      rfl
    rw [eq,Spec.map_id]
  let mark : AllFibrePoints189 F → markedPoints q K := fun x =>
    ⟨x.2.val ≫ g, by
      rw [Category.assoc,base,← Category.assoc,x.2.property.1,x.1.property.1,self]⟩
  have point (x : AllFibrePoints189 F) : ∃ c : hilbertChartPoints U p L,
      c.2.val ≫ U.f c.1 = f ≫ x.2.val := by
    obtain ⟨i,y,hy⟩ := hilbert_lift_field_point U x.2.val
    have hy' : (f ≫ y) ≫ U.f i = f ≫ x.2.val := by rw [Category.assoc,hy]
    have bp : (f ≫ y) ≫ U.f i ≫ p = f := by
      rw [← Category.assoc,hy',Category.assoc]
      dsimp only [p]
      rw [← Category.assoc x.2.val F.π F.t,x.2.property.1,x.1.property.1,Category.comp_id]
    exact ⟨⟨i,f ≫ y,bp⟩,hy'⟩
  choose lift hl using point
  let selected := fun x => code (lift x)
  have recover (x : AllFibrePoints189 F) :
      (H.classify _ (w.decode (selected x))).val = f ≫ (mark x).val := by
    dsimp only [selected,mark]
    rw [sound,← hg,← Category.assoc,hl,Category.assoc]
  have inj : Function.Injective (fun x => H.classify _ (w.decode (selected x))) := by
    intro a b h
    have hm : mark a = mark b := markedReflect195 (L := L) _ _
      ((recover a).symm.trans ((congrArg Subtype.val h).trans (recover b)))
    have he : a.2.val = b.2.val := (cancel_mono g).mp (congrArg Subtype.val hm)
    rcases a with ⟨a,x⟩
    rcases b with ⟨b,y⟩
    change x.val = y.val at he
    have ab : a = b := Subtype.ext (x.property.1.symm.trans
      ((congrArg (fun z => z ≫ F.π) he).trans y.property.1))
    cases ab
    have xy : x = y := Subtype.ext he
    cases xy
    rfl
  have cp : Function.Injective selected := by
    intro x y he
    apply inj
    change H.classify _ (w.decode (selected x)) = H.classify _ (w.decode (selected y))
    rw [he]
  refine ⟨g,iso,base,w,lift,selected,fun x => relation (lift x),recover,?_,
    fun _ _ _ _ => ⟨cp.eq_iff,inj.eq_iff⟩⟩
  intro x
  exact ⟨mark x,(recover x).symm,fun y hy =>
    markedReflect195 (L := L) y (mark x) (hy.trans (recover x))⟩

#print axioms HilbertGlobalData.geometricClassifier196
end Q473Plus.Effect.Payload
