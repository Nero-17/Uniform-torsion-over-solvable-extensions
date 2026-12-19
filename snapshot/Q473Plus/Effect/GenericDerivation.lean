import Q473Plus.Effect.GenericLift
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Opposite
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K]
  (π : X ⟶ Spec (CommRingCat.of K)) (V : X.Opens)

theorem generic_derivation (D : X.functionField →+ X.functionField)
    (mul : ∀ x y, D (x*y) = x*D y + y*D x)
    (zero : ∀ r, D (X.germToFunctionField ⊤ (baseRing π ⊤ r)) = 0)
    (regular : ∀ (U : X.Opens) [Nonempty U], IsAffineOpen U → U ≤ V →
      ∀ y : Γ(X,U), ∃ z : Γ(X,U), X.germToFunctionField U z = D (X.germToFunctionField U y)) :
    ∃ E : ∀ W : X.Opens, W ≤ V → (Γ(X,W) →+ Γ(X,W)),
      (∀ W g x y, E W g (x*y) = x*E W g y + y*E W g x) ∧
      (∀ {U W : X.Opens} (g : U ≤ V) (i : W ⟶ U) (x : Γ(X,U)),
        X.presheaf.map i.op (E U g x) = E W (i.le.trans g) (X.presheaf.map i.op x)) ∧
      (∀ W g r, E W g (baseRing π W r) = 0) ∧
      ∀ W g (x : Γ(X,W)) (_ : Nonempty W),
        X.germToFunctionField W (E W g x) = D (X.germToFunctionField W x) := by
  choose f hf using generic_lift V D regular
  have add (W : X.Opens) (g : W ≤ V) (x y : Γ(X,W)) : f W g (x+y) = f W g x + f W g y := by
    apply generic_ext
    intro ne
    rw [hf W g _ ne,map_add,map_add,map_add,hf W g _ ne,hf W g _ ne]
  refine ⟨fun W g => AddMonoidHom.mk' (f W g) (add W g),?_,?_,?_,hf⟩
  · intro W g x y
    change f W g (x*y) = x*f W g y + y*f W g x
    apply generic_ext
    intro ne
    rw [hf W g _ ne,map_mul,mul,map_add,map_mul,map_mul,hf W g _ ne,hf W g _ ne]
  · intro U W g i x
    apply generic_ext
    intro ne
    have : Nonempty U := ⟨⟨ne.some.val,i.le ne.some.property⟩⟩
    exact (generic_res i.le (f U g x)).trans ((hf U g x this).trans
      ((congrArg D (generic_res i.le x)).symm.trans (hf W (i.le.trans g) _ ne).symm))
  · intro W g r
    change f W g (baseRing π W r) = 0
    apply generic_ext
    intro ne
    rw [hf W g _ ne,base_germ,zero,map_zero]
end
end Q473Plus.Effect.Payload
