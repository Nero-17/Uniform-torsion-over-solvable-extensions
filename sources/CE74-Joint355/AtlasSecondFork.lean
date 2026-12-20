import AtlasLocalFork
import AtlasLocalOpen
import AtlasBranchLocal
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
variable {k : Type} [Field k]

theorem atlasSecondFork {a l c d : Ranked k} (ha : AtlasLocal a)
    (F : GeometricFamily k) (same : a.family = F)
    (U : F.X.Opens) (V : F.B.Opens) (le : U ≤ F.π ⁻¹ᵁ V)
    {Y : Scheme.{0}} [CompactSpace Y] [IrreducibleSpace Y]
    (q : U.toScheme ⟶ Y) (r : Y ⟶ V.toScheme)
    (eq : q ≫ r = F.π.resLE V U le)
    [LocallyOfFiniteType q] (ft : LocallyOfFiniteType (r ≫ V.ι ≫ F.t))
    {D : ℕ} (dim : topologicalKrullDim Y ≤ D) (low : D < a.d)
    (fib : ∀ z, topologicalKrullDim ↥(F.π ⁻¹' {z}) < a.r) :
    let B := (F.openImage U V le).overBranches q r
    ∀ (T : B.X.Opens) (W : B.B.Opens) (sub : T ≤ B.π ⁻¹ᵁ W),
    (W : Set B.B).Nonempty →
    l.family = B.closedRebase ⟨(W : Set B.B)ᶜ,W.isOpen.isClosed_compl⟩ →
    c.family = B.overHitComplement T W → d.family = B.openImage T W sub →
    l.d = D → c.d = D+1 → d.d = a.d →
    AtlasLocal l ∧ AtlasLocal c ∧ AtlasLocal d := by
  subst F
  have dy : topologicalKrullDim Y < a.d := lt_of_le_of_lt dim (Nat.cast_lt.mpr low)
  obtain ⟨b,hb,_,_,localB⟩ := atlasBranchLocal ha U V le q r eq ft dy fib
  intro B T W sub ne hl hc hd dl dc dd
  letI : IrreducibleSpace B.B := inferInstanceAs (IrreducibleSpace Y)
  obtain ⟨ll,cc⟩ := atlasLocalFork localB B hb T W ne dim hl hc dl dc
  refine ⟨ll,cc,?_⟩
  have trans (G : GeometricFamily k) (eg : b.family = G) (t : G.X.Opens) (w : G.B.Opens)
      (e : t ≤ G.π ⁻¹ᵁ w) (identity : d.family = G.openImage t w e)
      (bd : topologicalKrullDim G.B < d.d) : AtlasLocal d := by
    subst G
    exact localB.openImage t w e identity bd
  exact trans B hb T W sub hd (by rw [dd]; exact dy)
#print axioms atlasSecondFork
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
