import HilbertClassify
import HilbertGlue
import HilbertPointEquality

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y : Scheme.{0}}

abbrev markedPoints (p : X ⟶ Spec (.of K)) (L : Type) [Field L] [Algebra K L] :=
  {x : Spec (.of L) ⟶ X // x ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K L))}

/-- The orbit test takes only the maps on the individual Hilbert charts. -/
structure LocalMarkedTest (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (q : Y ⟶ Spec (.of K)) (f : ∀ i, U.X i ⟶ Y)
    (L : Type) [Field L] [Algebra K L] where
  Presentation : Type
  classify : Presentation → markedPoints q L
  framed : Function.Surjective classify
  equivalent : Presentation → Presentation → Prop
  comparison : ∀ a b, equivalent a b ↔ classify a = classify b
  Chart : Type
  index : Chart → U.I₀
  lift : ∀ c, Spec (.of L) ⟶ U.X (index c)
  pointBase : ∀ c, (lift c ≫ U.f (index c)) ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K L))
  cover : ∀ x : markedPoints p L, ∃ c, lift c ≫ U.f (index c) = x.val
  data : Chart → Presentation
  localClass : ∀ c, lift c ≫ f (index c) = (classify (data c)).val
  test : ∀ a, ∃! x : markedPoints p L,
    ∃ c, lift c ≫ U.f (index c) = x.val ∧ equivalent (data c) a

theorem hilbert_glued_iso [CharZero K] [IsIntegral X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated q] [Smooth q] (f : ∀ i, U.X i ⟶ Y)
    (mapBase : ∀ i, f i ≫ q = U.f i ≫ p)
    (reduced : ∀ i j, IsReduced (pullback (U.f i) (U.f j)))
    (agree : ∀ i j, ∀ (F : Type) [Field F] [IsAlgClosed F]
      (x : Spec (.of F) ⟶ pullback (U.f i) (U.f j)),
      x ≫ pullback.fst (U.f i) (U.f j) ≫ f i =
      x ≫ pullback.snd (U.f i) (U.f j) ≫ f j)
    (finiteType : ∀ g : X ⟶ Y, g ≫ q = p →
      IsSeparated g ∧ QuasiCompact g ∧ LocallyOfFiniteType g)
    (refs : SchemeCitations)
    (tests : ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra K F],
      Nonempty (LocalMarkedTest U p q f F)) :
    ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = f i) ∧ g ≫ q = p ∧ IsIso g := by
  have compat : ∀ i j, pullback.fst (U.f i) (U.f j) ≫ f i =
      pullback.snd (U.f i) (U.f j) ≫ f j := by
    intro i j
    letI := reduced i j
    refine hilbertPointEquality q _ _ ?_ (agree i j)
    rw [Category.assoc, Category.assoc, mapBase, mapBase, ← Category.assoc,
      pullback.condition, Category.assoc]
  obtain ⟨g,⟨glued,hg⟩,_⟩ := hilbert_glue_over U p q f compat mapBase
  obtain ⟨sep,qc,ft⟩ := finiteType g hg
  refine ⟨g,glued,hg,?_⟩
  apply marked_presentation_iso g q refs
  intro F _ _ _
  obtain ⟨h⟩ := tests F
  let base : h.Chart → markedPoints (g ≫ q) F :=
    fun c => ⟨h.lift c ≫ U.f (h.index c), by rw [hg]; exact h.pointBase c⟩
  refine ⟨{
    ChartPoint := h.Chart
    Presentation := h.Presentation
    base := base
    cover := ?_
    data := h.data
    classify := h.classify
    framed := h.framed
    equivalent := h.equivalent
    comparison := h.comparison
    localClass := ?_
    test := ?_
  }⟩
  · intro x
    obtain ⟨c,hc⟩ := h.cover ⟨x.val, by rw [← hg]; exact x.property⟩
    exact ⟨c,Subtype.ext hc⟩
  · intro c
    apply Subtype.ext
    change (h.lift c ≫ U.f (h.index c)) ≫ g = (h.classify (h.data c)).val
    rw [Category.assoc,glued,h.localClass]
  · intro a
    obtain ⟨x,⟨c,hc,ec⟩,unique⟩ := h.test a
    refine ⟨base c,⟨c,rfl,ec⟩,?_⟩
    rintro y ⟨d,rfl,ed⟩
    have eq := unique ⟨h.lift d ≫ U.f (h.index d),h.pointBase d⟩ ⟨d,rfl,ed⟩
    exact Subtype.ext ((congrArg Subtype.val eq).trans hc.symm)

end Q473Plus.Effect.Payload
