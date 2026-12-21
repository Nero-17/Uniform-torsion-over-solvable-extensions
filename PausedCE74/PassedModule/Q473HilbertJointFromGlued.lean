import SamplesJointClass189
import Q473HilbertFamilyOrdered

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000

theorem HilbertGlobalData.jointFromGlued473 {K : Type} [Field K] [NumberField K]
    [Encodable K] [DecidableEq K] (F : GeometricFamily K)
    (U : F.X.OpenCover.{0}) 

    {Y E : Scheme.{0}}  {q : Y ⟶ Spec (.of K)}

    (H : FineHilbertRepresentation q) (u : E ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ F.π ≫ F.t))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (w : HilbertGlobalData (L := K) H u U (F.π ≫ F.t) families r valid orbit D)
    (A : H.Family (F.π ≫ F.t)) (glued : ∀ i, H.familyAlong473 A (U.f i) = families i)
    (g : F.X ⟶ Y) [IsIso g] (hg : ∀ i, U.f i ≫ g = H.maps U (F.π ≫ F.t) families i) :
    ∃ (lift : AllFibrePoints189 F → hilbertChartPoints U (F.π ≫ F.t) K)
      (code : AllFibrePoints189 F → {z : Fin n → K // Query.holds (id : K → K) valid z}),
      (∀ x, (chartImage U (F.π ≫ F.t) (lift x)).val = x.2.val) ∧
      (∀ x, Joint.relation D.2.2.2 (id : K → K) (code x).val (w.param.localCode (lift x))) ∧
      (∀ x, (H.classify _ (w.decode (code x))).val = x.2.val ≫ g) ∧
      (∀ x, w.decode (code x) = H.fibre A (chartImage U (F.π ≫ F.t) (lift x))) ∧
      Function.Injective (fun x => H.classify _ (w.decode (code x))) ∧
      ∀ j : ℕ, ∀ xs : Fin j → AllFibrePoints189 F, ∀ i k,
        (code (xs i) = code (xs k) ↔ xs i = xs k) ∧
        (H.classify _ (w.decode (code (xs i))) = H.classify _ (w.decode (code (xs k))) ↔
          xs i = xs k) := by
  classical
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
  have decoded (x : AllFibrePoints189 F) : w.decode (pack x) =
      H.fibre A (chartImage U (F.π ≫ F.t) (lift x.1 x.2)) := by
    apply (H.classify _).injective
    apply Subtype.ext
    rw [recover x, H.naturality, H.familyFromCharts473 U _ families A glued g hg,
      (spec x.1).1 x.2]
  exact ⟨fun x => lift x.1 x.2,pack,fun x => (spec x.1).1 x.2,
    fun x => (spec x.1).2.1 x.2,recover,decoded,inj,fun _ _ _ _ => ⟨cp.eq_iff,inj.eq_iff⟩⟩

#print axioms HilbertGlobalData.jointFromGlued473
end Q473Plus.Effect.Payload

