import Q473Plus.Effect.RatioSections
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
variable {X : Scheme.{0}} {J S : Type} [Field S] (U : J → X.Opens)

structure Transitions where
  val : ∀ i j, Γ(X,U i ⊓ U j)
  mul : ∀ (V : X.Opens) (i j k : J) (a : V ≤ U i) (b : V ≤ U j) (c : V ≤ U k),
    X.presheaf.map (homOfLE (le_inf a b)).op (val i j) *
      X.presheaf.map (homOfLE (le_inf b c)).op (val j k) =
      X.presheaf.map (homOfLE (le_inf a c)).op (val i k)
  one : ∀ i, X.presheaf.map (homOfLE (le_inf (le_refl (U i)) le_rfl)).op (val i i) = 1

variable [IsIntegral X] (p : X) (hp : ∀ i, p ∈ U i)
  (e : X.presheaf.stalk p ≃+* S) (z : J → S)

theorem make_transitions (nz : ∀ i, z i ≠ 0) (r : ∀ i j, Γ(X,U i ⊓ U j))
    (ratio : ∀ i j, e (X.presheaf.germ (U i ⊓ U j) p ⟨hp i,hp j⟩ (r i j)) * z i = z j) :
    ∃ a : Transitions U, a.val = r := by
  have test (V : X.Opens) (h : p ∈ V) (i j : J) (g : V ≤ U i ⊓ U j) :
      e (X.presheaf.germ V p h (X.presheaf.map (homOfLE g).op (r i j))) * z i = z j := by
    rw [← ConcreteCategory.comp_apply]
    erw [X.presheaf.germ_res]
    exact ratio i j
  refine ⟨⟨r,?_,?_⟩,rfl⟩
  · intro V i j k a b c
    let W := U i ⊓ U j ⊓ U k
    have h : p ∈ W := ⟨⟨hp i,hp j⟩,hp k⟩
    have l : W ≤ U i ⊓ U j := inf_le_left
    have m : W ≤ U j ⊓ U k := le_inf (l.trans inf_le_right) inf_le_right
    have n : W ≤ U i ⊓ U k := le_inf (l.trans inf_le_left) inf_le_right
    have eq : X.presheaf.map (homOfLE l).op (r i j) *
        X.presheaf.map (homOfLE m).op (r j k) = X.presheaf.map (homOfLE n).op (r i k) := by
      apply germ_injective_of_isIntegral X p h
      apply e.injective
      apply mul_right_cancel₀ (nz i)
      rw [map_mul,map_mul,mul_comm _ (e _),mul_assoc,test W h i j l,test W h j k m,test W h i k n]
    have q := congrArg (X.presheaf.map (homOfLE (le_inf (le_inf a b) c)).op) eq
    rw [map_mul,← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply,← Functor.map_comp,← Functor.map_comp,← Functor.map_comp] at q
    exact q
  · intro i
    apply germ_injective_of_isIntegral X p (hp i)
    apply e.injective
    apply mul_right_cancel₀ (nz i)
    rw [test,map_one,map_one,one_mul]
end
end Q473Plus.Effect.Payload
