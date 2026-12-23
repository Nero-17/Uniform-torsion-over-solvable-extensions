import s04_1240_3_generic_component
import s04_1240_3_quasifinite_component_dimension
import s04_934_base_drop

open AlgebraicGeometry CategoryTheory Topology Order TopologicalSpace
namespace Q473.PureComponent1240

theorem pure_component_dominance {K : Type} [Field K] {X Y : Scheme.{0}}
    [IsIntegral Y] (π : Y ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType π] [QuasiCompact π]
    (f : X ⟶ Y) [QuasiCompact f] [LocallyQuasiFinite f]
    [LocallyOfFiniteType (f ≫ π)] (hs : Function.Surjective f)
    (hp : ∀ C ∈ irreducibleComponents X, ∀ D ∈ irreducibleComponents X,
      topologicalKrullDim C = topologicalKrullDim D)
    (C : Set X) (hC : C ∈ irreducibleComponents X) :
    Dense (f '' C) := by
  haveI : IsNoetherian Y :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian π
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace π }
  obtain ⟨n, hn, _⟩ := ComponentDimension1240.function_field_dimension π
  obtain ⟨_, D, _, hD, _, hd, _⟩ :=
    GenericComponent1240.lift_generic f hs (genericPoint Y) (genericPoint_spec Y)
  have he : topologicalKrullDim (closure (f '' C)) = topologicalKrullDim Y := by
    rw [← ComponentDimension1240.component_dimension π f C hC, hp C hC D hD,
        ComponentDimension1240.component_dimension π f D hD, hd]
    exact IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ Y).isHomeomorph
  intro y
  by_contra hy
  have hne : ((closure (f '' C))ᶜ : Set Y).Nonempty := ⟨y, hy⟩
  have hlt := (BaseDrop934.base_drop hn isClosed_closure.isOpen_compl hne).1
  rw [compl_compl, he] at hlt
  exact (lt_irrefl _ hlt)

end Q473.PureComponent1240
#print axioms Q473.PureComponent1240.pure_component_dominance
