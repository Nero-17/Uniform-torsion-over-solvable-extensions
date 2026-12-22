import Mathlib
namespace Q473Plus.Effect.Degree
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} [IsIntegral X] {I : Type} [Fintype I]

theorem finite_generic_coordinates (U : X.Opens) (hu : genericPoint X ∈ U)
    (x : I → X.functionField) :
    ∃ W : X.Opens, W ≤ U ∧ ∃ hw : genericPoint X ∈ W, ∃ c : I → Γ(X,W),
      ∀ i, X.presheaf.germ W (genericPoint X) hw (c i) = x i := by
  choose A hA y hy using fun i => X.presheaf.exists_germ_eq (x i)
  let W := U ⊓ iInf A
  have hw : genericPoint X ∈ W := by
    refine ⟨hu,?_⟩
    change genericPoint X ∈ (↑(iInf A) : Set X)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.mpr hA
  have le (i : I) : W ≤ A i := inf_le_right.trans (iInf_le A i)
  refine ⟨W,inf_le_left,hw,fun i => X.presheaf.map (homOfLE (le i)).op (y i),?_⟩
  intro i
  rw [X.presheaf.germ_res_apply]
  exact hy i

theorem generic_lattice_surjective {V : Type} [AddCommGroup V] [Module X.functionField V]
    (L : X.Opens → Set V) (U : X.Opens) (hu : genericPoint X ∈ U)
    (b : Module.Basis I X.functionField V)
    (lat : ∀ W ≤ U, ∀ hw : genericPoint X ∈ W, ∀ c : I → Γ(X,W),
      (∑ i, X.presheaf.germ W (genericPoint X) hw (c i) • b i) ∈ L W)
    (v : V) : ∃ W : X.Opens, W ≤ U ∧ genericPoint X ∈ W ∧ v ∈ L W := by
  obtain ⟨W,le,hw,c,hc⟩ := finite_generic_coordinates U hu (b.repr v)
  refine ⟨W,le,hw,?_⟩
  have h := lat W le hw c
  simpa only [hc, b.sum_repr] using h
#print axioms generic_lattice_surjective
end Q473Plus.Effect.Degree
