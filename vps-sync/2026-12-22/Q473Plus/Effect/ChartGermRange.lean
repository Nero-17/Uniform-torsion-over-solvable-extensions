import Q473Plus.Effect.SectionField
namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Payload
variable {X : Scheme.{0}} [IsIntegral X]

set_option backward.isDefEq.respectTransparency false in
theorem chart_germ_range (M : X.Modules) (U : X.Opens) (h : genericPoint X ∈ U)
    (A : Subring X.functionField)
    (lift : ∀ a : A, ∃ r : Γ(X,U), X.presheaf.germ U _ h r = (a : X.functionField))
    {J : Type} (u : J → stalkSpace M (genericPoint X))
    (hu : ∀ j, ∃ s : Γ(M,U), M.presheaf.germ U _ h s = u j)
    (v : stalkSpace M (genericPoint X)) (hv : v ∈ Submodule.span A (Set.range u)) :
    ∃ s : Γ(M,U), M.presheaf.germ U _ h s = v := by
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,rfl⟩ := hy
    exact hu j
  | zero => exact ⟨0,map_zero _⟩
  | add a b _ _ ha hb =>
    obtain ⟨s,rfl⟩ := ha
    obtain ⟨t,rfl⟩ := hb
    exact ⟨s+t,map_add _ _ _⟩
  | smul a y _ ih =>
    obtain ⟨s,rfl⟩ := ih
    obtain ⟨r,hr⟩ := lift a
    refine ⟨r • s,?_⟩
    erw [(underlyingModule M).germ_smul _ _ h r s,hr]
    rfl
end Q473Plus.Effect.Degree
