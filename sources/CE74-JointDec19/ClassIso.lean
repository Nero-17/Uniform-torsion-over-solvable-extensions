import ClassBijective
import HilbertMapProperties
import ClassInjective
import ClassOnto

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

attribute [local instance] HilbertReal24ClassOrbit.add HilbertReal24ClassOrbit.modF

theorem hilbert_classification_iso
    {X E Y : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {R : Type} {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}
    {K : Type} [Field K] [CharZero K] [IsIntegral X] [IsIntegral Y]
    (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) [IsSeparated q]
    [Smooth q] [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p] (refs : SchemeCitations)
    (f : ∀ i, U.X i ⟶ Y) (mapBase : ∀ i, f i ≫ q = U.f i ≫ p)
    (data : ∀ (F : Type) [Field F] [IsAlgClosed F], HilbertReal24Frames u U F R n r orbit)
    (valid : Query R (Fin n))
    (classes : ∀ (F : Type) [Field F] [IsAlgClosed F],
      HilbertReal24ClassOrbit (data F) f valid)
    (frames : ∀ (F : Type) [Field F] [IsAlgClosed F] (y : Spec (.of F) ⟶ Y),
      ∃ b, Query.holds (data F).c valid ((classes F).embed y b))
    (representatives : ∀ (F : Type) [Field F] [IsAlgClosed F]
      (z : {z : Fin n → F // Query.holds (data F).c valid z}),
      ∃ (i : U.I₀) (x : Spec (.of F) ⟶ U.X i),
        Query.holds (data F).c orbit (Sum.elim z.val ((data F).read i x)))
    (unique : ∀ (F : Type) [Field F] [IsAlgClosed F] (i j : U.I₀)
      (a : Spec (.of F) ⟶ U.X i) (b : Spec (.of F) ⟶ U.X j),
      Query.holds (data F).c orbit (Sum.elim ((data F).read i a) ((data F).read j b)) →
      a ≫ U.f i = b ≫ U.f j) :
    ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = f i) ∧ g ≫ q = p ∧ IsIso g := by
  obtain ⟨g,⟨hg,hp,bij⟩,_⟩ := hilbert_classification_glued p q f mapBase data valid classes
    frames representatives unique
  obtain ⟨sep,qc,ft⟩ := hilbert_map_properties p q g hp
  refine ⟨g,hg,hp,?_⟩
  apply classifying_iso g q refs
  intro L _ _ _
  constructor
  · intro x y h
    apply Subtype.ext
    exact (bij L).1 (congrArg Subtype.val h)
  · intro y
    obtain ⟨x,hx⟩ := (bij L).2 y.val
    refine ⟨⟨x,?_⟩,Subtype.ext hx⟩
    change x ≫ g = y.val at hx
    rw [← Category.assoc, hx]
    exact y.property

#print axioms hilbert_classification_iso
end Q473Plus.Effect.Payload

