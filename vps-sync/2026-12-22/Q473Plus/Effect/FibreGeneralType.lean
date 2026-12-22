import Q473Plus.Effect.RelativeImmersion
import Q473Plus.Effect.FibreGraph
import Q473Plus.Effect.SchemeCitations
import Q473Plus.Effect.ThreePieces
import Q473Plus.Effect.BuildTower
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {k : Type} [Field k] (F : GeometricFamily k)

/-- Test general type on a nonempty open of each integral smooth projective
model immersed in a geometric fibre. The test is independent of the
chosen compactification and does not ask that the base be of general type. -/
def FibreGeneralType : Prop :=
  ∀ {E : Type} [Field E] [IsAlgClosed E] (b : Spec (CommRingCat.of E) ⟶ F.B)
    {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (CommRingCat.of E))
    [Smooth t] [IsProper t] {I : Type} [Fintype I] (g : X ⟶ projective I)
    [IsClosedImmersion (prod.lift t g)] (U : X.Opens) [Nonempty U]
    (i : U.toScheme ⟶ F.X) (eq : i ≫ F.π = (U.ι ≫ t) ≫ b)
    [IsImmersion (pullback.lift i (U.ι ≫ t) eq)] (n : ℕ), 0 < n →
    topologicalKrullDim X = n → ∃ D, fixedCanonical t D ∧ ratioDimension t D = n


variable {F} {G : GeometricFamily k}
theorem FibreGeneralType.restrict (prop : F.FibreGeneralType)
    (i : G.X ⟶ F.X) (u : G.B ⟶ F.B) (eq : i ≫ F.π = G.π ≫ u)
    (hi : IsImmersion (pullback.lift i G.π eq)) : G.FibreGeneralType := by
  intro E _ _ b X _ t _ _ I _ g _ U _ j w hj n hn dim
  have e : (j ≫ i) ≫ F.π = (U.ι ≫ t) ≫ b ≫ u := by
    rw [Category.assoc,eq,← Category.assoc,w,Category.assoc]
  have hm : IsImmersion (pullback.lift (j ≫ i) (U.ι ≫ t) e) :=
    relative_immersion_comp w eq hj hi
  exact prop (b ≫ u) t g U (j ≫ i) e n hn dim

theorem FibreGeneralType.cartesian (prop : F.FibreGeneralType)
    (i : G.X ⟶ F.X) (u : G.B ⟶ F.B) (sq : IsPullback i G.π F.π u) :
    G.FibreGeneralType :=
  prop.restrict i u sq.w (relative_immersion_pullback sq)

theorem FibreGeneralType.immersion (prop : F.FibreGeneralType)
    (i : G.X ⟶ F.X) (hi : IsImmersion i) (u : G.B ⟶ F.B) (eq : i ≫ F.π = G.π ≫ u) :
    G.FibreGeneralType := by
  apply prop.restrict i u eq
  have : IsImmersion (pullback.lift i G.π eq ≫ pullback.fst F.π u) := by
    rw [pullback.lift_fst]
    infer_instance
  exact IsImmersion.of_comp _ (pullback.fst F.π u)

theorem FibreGeneralType.powers (prop : F.FibreGeneralType) (T : Tower F)
    (V : ∀ i, Set ↥(T.W i)) (i : ℕ) : (T.fibrePart V i).FibreGeneralType :=
  prop.cartesian (T.j i) (T.q i) (T.cart i).flip

theorem FibreGeneralType.openImage (prop : F.FibreGeneralType)
    (U : F.X.Opens) (V : F.B.Opens) (e : U ≤ F.π ⁻¹ᵁ V) :
    (F.openImage U V e).FibreGeneralType :=
  prop.immersion (G := F.openImage U V e) U.ι (inferInstanceAs (IsImmersion U.ι)) V.ι (Scheme.Hom.resLE_comp_ι F.π e).symm

theorem FibreGeneralType.branches (prop : F.FibreGeneralType) {T : Scheme.{0}}
    (q : F.X ⟶ T) (r : T ⟶ F.B) (eq : q ≫ r = F.π) :
    (F.overBranches q r).FibreGeneralType :=
  prop.immersion (G := F.overBranches q r) (𝟙 F.X) (inferInstanceAs (IsImmersion (𝟙 F.X))) r ((Category.id_comp F.π).trans eq.symm)

theorem FibreGeneralType.closedRebase (prop : F.FibreGeneralType)
    (S : TopologicalSpace.Closeds F.B) : (F.closedRebase S).FibreGeneralType :=
  prop.cartesian (pullback.snd _ F.π) _ (IsPullback.of_hasPullback _ F.π).flip
theorem FibreGeneralType.closedOverOpen (prop : F.FibreGeneralType)
    (op : IsOpen F.base) (cl : IsClosed F.total) :
    (F.closedOverOpen op cl).FibreGeneralType := by
  let i := (F.totalIdeal cl).subschemeι
  let u := (F.openBase op).ι
  let j := pullback.snd u (i ≫ F.π) ≫ i
  have hj : IsImmersion j := by unfold j i u; infer_instance
  have eq : j ≫ F.π = pullback.fst u (i ≫ F.π) ≫ u := by
    unfold j; rw [Category.assoc, ← pullback.condition]
  intro E _ _ b
  exact FibreGeneralType.immersion (F := F) (G := F.closedOverOpen op cl) prop j hj u eq (E := E) b

theorem FibreGeneralType.hit (prop : F.FibreGeneralType)
    (U : F.X.Opens) (V : F.B.Opens) : (F.overHitComplement U V).FibreGeneralType :=
  FibreGeneralType.closedOverOpen
    (F := {F with base := (V : Set F.B), total := (U : Set F.X)ᶜ}) prop
    V.isOpen U.isOpen.isClosed_compl
#print axioms FibreGeneralType.hit
#print axioms FibreGeneralType.restrict
#print axioms FibreGeneralType.powers
end Q473Plus.Effect.Payload.GeometricFamily
