import TreeActual72
namespace Q473Plus.Effect.FiniteProof
open Payload Payload.GeometricFamily
open CategoryTheory Topology TopologicalSpace Strat22 Strat23Support

set_option maxHeartbeats 500000

def finiteOpenLiveNative32 {K : Type} [Field K] (G C : GeometricFamily K)
    (p : C.X ⟶ G.B) : Prop :=
  ∀ y : C.X, ∃ u ∈ G.base,
    let F := ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {u}))
    let H := ↥(Subtype.val ⁻¹' C.total : Set ↥(p ⁻¹' {p y}))
    NoetherianSpace F ∧ ∃ (k : ℕ) (V : Fin k → Set F), (∀ i, IsOpen (V i)) ∧
      (∀ Z ∈ irreducibleComponents F, (size G).1.pred ≤ topologicalKrullDim ↥Z →
        ∃ i, (Z ∩ V i).Nonempty) ∧
      ∃ g : H → F, IsInducing g ∧ ∀ z i, g z ∉ V i

theorem finiteOpenOfSingleNative32 {K : Type} [Field K] (G C : GeometricFamily K)
    (p : C.X ⟶ G.B) (live : OutFibreNative17 G C p) :
    finiteOpenLiveNative32 G C p := by
  intro y
  obtain ⟨u, hu, noeth, W, op, meet, emb, he⟩ := live y
  refine ⟨u, hu, noeth, 1, fun _ => W, fun _ => op, ?_, Subtype.val ∘ emb,
    IsInducing.subtypeVal.comp he, ?_⟩
  · intro Z hZ large
    exact ⟨0, meet Z hZ large⟩
  · intro v _
    exact (emb v).property

#print axioms finiteOpenOfSingleNative32


end Q473Plus.Effect.FiniteProof
