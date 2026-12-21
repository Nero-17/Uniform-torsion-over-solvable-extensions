import InnerPathCartesian62

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Extend19
open Payload.GeometricFamily Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)

def InnerPathTableCartesian65 (w : wideNode J D) {n : ℕ}
    (H : GeometricFamily (F n)) : Prop :=
  ∃ e : n = w.2.1,
    let H' := Eq.mp (congrArg (fun l => GeometricFamily (F l)) e) H
    let G := Strat23Support.tableFamily J F cs f N w
    ∃ (u : G.B ⟶ H'.B) (v : G.X ⟶ H'.X), IsOpenImmersion u ∧
      u ≫ H'.t = G.t ∧ IsPullback G.π v u H'.π ∧ H'.base ⊆ Set.range u

theorem innerPathTableCartesianCover65 (w : wideNode J D) {n : ℕ}
    (H : GeometricFamily (F n)) (h : InnerPathTableCartesian65 J F cs f N w H) :
    InnerPathAtlasCover62 H (Strat23Support.tableFamily J F cs f N w).occurs := by
  obtain ⟨e,p⟩ := h
  subst n
  obtain ⟨u,v,hu,structural,sq,base⟩ := p
  exact innerPathCartesian62 J F cs f N w H u v hu structural sq base

theorem innerPathIndexedCartesian65 (b : wideNode J D) (fs : List (wideNode J D))
    {n : ℕ} {a : Ranked (F n)} (s : Stage a fs.length)
    (first : InnerPathTableCartesian65 J F cs f N b (a.family.powers.basePart s.V))
    (child : ∀ j : Fin fs.length, InnerPathTableCartesian65 J F cs f N (fs.get j)
      (a.family.powers.fibrePart s.V j.val)) :
    InnerPathAtlasCover62 (a.family.powers.basePart s.V)
      (Strat23Support.tableFamily J F cs f N b).occurs ∧
    ∀ j, j < fs.length → InnerPathAtlasCover62 (a.family.powers.fibrePart s.V j)
      (Strat23Support.tableFamily J F cs f N (fs[j]?.getD b)).occurs := by
  refine ⟨innerPathTableCartesianCover65 J F cs f N b _ first, ?_⟩
  intro j hj
  rw [List.getElem?_eq_getElem hj]
  exact innerPathTableCartesianCover65 J F cs f N (fs.get ⟨j,hj⟩) _ (child ⟨j,hj⟩)

#print axioms innerPathIndexedCartesian65
end Q473Plus.Effect.FiniteProof
