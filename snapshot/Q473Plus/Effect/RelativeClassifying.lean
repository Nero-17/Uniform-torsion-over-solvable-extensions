import Q473Plus.Effect.SeparatedGraph
import Q473Plus.Effect.NormalChart
import Q473Plus.Effect.ImageRing
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry

theorem relative_separated_iso {X Y S : Scheme.{0}} (f : X ⟶ Y) (π : Y ⟶ S)
    [IsSeparated f] [QuasiCompact f] [LocallyOfFiniteType f] [IsIntegral X] [IsIntegral Y] [CharZero Y.functionField]
    (normal : ∀ U : Y.Opens, IsAffineOpen U → Nonempty U → IsIntegrallyClosed Γ(Y,U))
    (points : ∀ (L : Type) [Field L] [IsAlgClosed L] (s : Spec (.of L) ⟶ S),
      Function.Bijective (fun g : {g : Spec (.of L) ⟶ X // g ≫ f ≫ π = s} =>
        (⟨g.val ≫ f, by rw [Category.assoc, g.property]⟩ :
          {g : Spec (.of L) ⟶ Y // g ≫ π = s}))) : IsIso f := by
  apply separated_graph_iso f normal
  intro L _ _
  constructor
  · intro a b e
    change a ≫ f = b ≫ f at e
    have hb : b ≫ f ≫ π = a ≫ f ≫ π := by rw [← Category.assoc, ← e, Category.assoc]
    exact congrArg Subtype.val ((points L (a ≫ f ≫ π)).1
      (a₁ := ⟨a,rfl⟩) (a₂ := ⟨b,hb⟩) (Subtype.ext e))
  · intro y
    obtain ⟨g,hg⟩ := (points L (y ≫ π)).2 ⟨y,rfl⟩
    exact ⟨g.val, congrArg Subtype.val hg⟩

theorem classifying_iso {X Y : Scheme.{0}} {K : Type} [Field K] [CharZero K]
    (f : X ⟶ Y) (π : Y ⟶ Spec (.of K))
    [IsSeparated f] [QuasiCompact f] [LocallyOfFiniteType f] [IsIntegral X] [IsIntegral Y]
    [Smooth π] (refs : SchemeCitations)
    (points : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Function.Bijective (fun g : {g : Spec (.of L) ⟶ X //
          g ≫ f ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K L))} =>
        (⟨g.val ≫ f, by rw [Category.assoc, g.property]⟩ :
          {g : Spec (.of L) ⟶ Y // g ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K L))}))) :
    IsIso f := by
  let := baseField π
  have : CharZero Y.functionField := charZero_of_injective_algebraMap (algebraMap K Y.functionField).injective
  apply relative_separated_iso f π (normal_chart_of_smooth π refs)
  intro L _ _ s
  let := (Spec.preimage s).hom.toAlgebra
  have e : s = Spec.map (CommRingCat.ofHom (algebraMap K L)) := (Spec.map_preimage s).symm
  rw [e]
  exact points L

end Q473Plus.Effect.Payload
