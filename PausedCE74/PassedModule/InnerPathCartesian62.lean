import InnerPathAtlasPull62
import Mathlib.AlgebraicGeometry.PullbackCarrier

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Extend19
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem innerPathCartesian62 {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (a : wideNode J D) (H : GeometricFamily (F a.2.1)) :
    let G := Strat23Support.tableFamily J F cs f N a
    ∀ (u : G.B ⟶ H.B) (v : G.X ⟶ H.X), IsOpenImmersion u →
      u ≫ H.t = G.t → IsPullback G.π v u H.π → H.base ⊆ Set.range u →
      InnerPathAtlasCover62 H G.occurs := by
  intro G u v hu structural sq base
  have hv : IsOpenImmersion v := MorphismProperty.of_isPullback sq hu
  refine ⟨G,rfl,rfl,subset_closure,u,v,hu,hv,structural,sq.w,base,?_⟩
  intro x _ hx
  obtain ⟨b,hb⟩ := base hx
  obtain ⟨y,_,hy⟩ := Scheme.exists_preimage_of_isPullback sq b x hb
  exact ⟨y,hy⟩

#print axioms innerPathCartesian62
end Q473Plus.Effect.FiniteProof
