import HilbertMapProperties
import HilbertOverlap

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {K : Type} [Field K] {X Y : Scheme.{0}}

abbrev hilbertChartPoints (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (L : Type) [Field L] [Algebra K L] :=
  Σ i : U.I₀, markedPoints (U.f i ≫ p) L

noncomputable def chartImage (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    {L : Type} [Field L] [Algebra K L]
    (c : hilbertChartPoints U p L) : markedPoints p L :=
  ⟨c.2.val ≫ U.f c.1, by rw [Category.assoc]; exact c.2.property⟩

structure HilbertOrbitData (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (q : Y ⟶ Spec (.of K)) (f : ∀ i, U.X i ⟶ Y)
    (L : Type) [Field L] [Algebra K L] where
  Presentation : Type
  classify : Presentation → markedPoints q L
  framed : Function.Surjective classify
  equivalent : Presentation → Presentation → Prop
  comparison : ∀ a b, equivalent a b ↔ classify a = classify b
  data : hilbertChartPoints U p L → Presentation
  evaluation : ∀ c, c.2.val ≫ f c.1 = (classify (data c)).val
  overlap : ∀ c d, chartImage U p c = chartImage U p d → equivalent (data c) (data d)
  test : ∀ a, ∃! x : markedPoints p L,
    ∃ c, chartImage U p c = x ∧ equivalent (data c) a

variable {U : X.OpenCover.{0}} {p : X ⟶ Spec (.of K)}
    {q : Y ⟶ Spec (.of K)} {f : ∀ i, U.X i ⟶ Y}

def HilbertOrbitData.toLocal {L : Type} [Field L] [Algebra K L]
    (h : HilbertOrbitData U p q f L) : LocalMarkedTest U p q f L where
  Presentation := h.Presentation
  classify := h.classify
  framed := h.framed
  equivalent := h.equivalent
  comparison := h.comparison
  Chart := hilbertChartPoints U p L
  index := Sigma.fst
  lift := fun c => c.2.val
  pointBase := fun c => (chartImage U p c).property
  cover := by
    intro x
    obtain ⟨i,y,hy⟩ := hilbert_lift_field_point U x.val
    have base : y ≫ U.f i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
      rw [← Category.assoc,hy,x.property]
    exact ⟨⟨i,y,base⟩,hy⟩
  data := h.data
  localClass := h.evaluation
  test := by
    intro a
    obtain ⟨x,⟨c,hc,ec⟩,uniq⟩ := h.test a
    refine ⟨x,⟨c,congrArg Subtype.val hc,ec⟩,?_⟩
    rintro y ⟨d,hd,ed⟩
    exact uniq y ⟨d,Subtype.ext hd,ed⟩

theorem hilbert_local_iso [CharZero K] [IsIntegral X] [IsIntegral Y]
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    (mapBase : ∀ i, f i ≫ q = U.f i ≫ p)
    (tests : ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra K F],
      Nonempty (HilbertOrbitData U p q f F)) :
    ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = f i) ∧ g ≫ q = p ∧ IsIso g := by
  refine hilbert_glued_iso U p q f mapBase (hilbert_overlap_reduced U) ?_
    (hilbert_map_properties p q) refs ?_
  · intro i j F _ _ x
    let a := x ≫ pullback.fst (U.f i) (U.f j)
    let b := x ≫ pullback.snd (U.f i) (U.f j)
    have e : a ≫ U.f i = b ≫ U.f j := by
      simp only [a,b,Category.assoc,pullback.condition]
    let r := a ≫ U.f i ≫ p
    letI := (Spec.preimage r).hom.toAlgebra
    have h : r = Spec.map (CommRingCat.ofHom (algebraMap K F)) :=
      (Spec.map_preimage r).symm
    have h' : b ≫ U.f j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K F)) := by
      rw [← Category.assoc,← e,Category.assoc]
      exact h
    let c : hilbertChartPoints U p F := ⟨i,a,h⟩
    let d : hilbertChartPoints U p F := ⟨j,b,h'⟩
    obtain ⟨D⟩ := tests F
    have eq := (D.comparison _ _).mp (D.overlap c d (Subtype.ext e))
    have same := (D.evaluation c).trans ((congrArg Subtype.val eq).trans (D.evaluation d).symm)
    rw [← Category.assoc,← Category.assoc]
    exact same
  · intro F _ _ _
    obtain ⟨D⟩ := tests F
    exact ⟨D.toLocal⟩

end Q473Plus.Effect.Payload
