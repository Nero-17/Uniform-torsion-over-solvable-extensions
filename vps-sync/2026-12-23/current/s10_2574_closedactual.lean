import Mathlib
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
noncomputable section
namespace Q473.CE74.Support2574
universe u
variable {X : Scheme.{u}} (G : X.Modules)

def restrictSection {V U : X.Opens} (i : V ⟶ U) (s : Γ(G,U)) : Γ(G,V) :=
  G.presheaf.map i.op s

/-- Local finite generation, written on germs. A representation may
always be taken inside any prescribed smaller neighbourhood. -/
def LocalFiniteGenerators : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ n : ℕ, ∃ s : Fin n → Γ(G,U),
    ∀ (V : X.Opens), V ≤ U → ∀ (y : X), y ∈ V →
      ∀ t : G.presheaf.stalk y, ∃ W : X.Opens, ∃ hy : y ∈ W, ∃ i : W ⟶ V,
        ∃ j : W ⟶ U, ∃ a : Fin n → Γ(X,W),
          G.presheaf.germ W y hy (∑ k, a k • restrictSection G j (s k)) = t

theorem support_closed (gen : LocalFiniteGenerators G) :
    IsClosed {x : X | ¬ Subsingleton (G.presheaf.stalk x)} := by
  classical
  rw [← isOpen_compl_iff]
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  have hz : Subsingleton (G.presheaf.stalk x) := not_not.mp hx
  obtain ⟨U,hU,n,s,hs⟩ := gen x
  have vanish (k : Fin n) : ∃ V : X.Opens, x ∈ V ∧ ∃ i : V ⟶ U,
      restrictSection G i (s k) = 0 := by
    obtain ⟨V,hV,i,j,h⟩ := G.presheaf.germ_eq x hU hU (s k) 0 (hz.elim _ _)
    exact ⟨V,hV,i,h.trans (map_zero (G.presheaf.map j.op).hom)⟩
  choose V hV i hi using vanish
  let B : X.Opens := U ⊓ ⨅ k, V k
  let T : X.Opens := ⟨⋂ k, (V k : Set X),
    isOpen_iInter_of_finite (fun k => (V k).isOpen)⟩
  have tx : x ∈ T := Set.mem_iInter.mpr hV
  have tl : T ≤ ⨅ k, V k := by
    apply le_iInf
    intro k z hz
    exact Set.mem_iInter.mp (show z ∈ ⋂ i, (V i : Set X) from hz) k
  have bx : x ∈ B := ⟨hU, tl tx⟩
  refine ⟨(B : Set X), ?_, B.isOpen, bx⟩
  intro y hy
  change ¬ ¬ Subsingleton (G.presheaf.stalk y)
  apply not_not.mpr
  have zero (t : G.presheaf.stalk y) : t = 0 := by
    obtain ⟨W,hw,p,j,a,ha⟩ := hs B inf_le_left y hy t
    have vanishW (k : Fin n) : restrictSection G j (s k) = 0 := by
      let q : W ⟶ V k := p ≫ homOfLE (show B ≤ V k from inf_le_right.trans (iInf_le V k))
      have hj : j = q ≫ i k := Subsingleton.elim _ _
      rw [hj]
      unfold restrictSection
      rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
      exact (congrArg (fun z => G.presheaf.map q.op z) (hi k)).trans
        (map_zero (G.presheaf.map q.op).hom)
    have sumzero : (∑ k, a k • restrictSection G j (s k)) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rw [vanishW, smul_zero]
    rw [← ha, sumzero]
    exact map_zero (G.presheaf.germ W y hw).hom
  exact ⟨fun a b => (zero a).trans (zero b).symm⟩

#print axioms support_closed
end Q473.CE74.Support2574