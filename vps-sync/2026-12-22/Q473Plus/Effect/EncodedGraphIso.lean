import Q473Plus.Effect.BijectiveSentence
import Q473Plus.Effect.RelativeGraph
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Atlas

theorem encoded_bijective {X Y A B : Type} (f : X → Y) (P : B → Prop) (G : A → B → Prop)
    (h : ∀ b, P b → ∃! a, G a b)
    (target : Y → B) (ht : ∀ y, P (target y))
    (coords : ∀ y, {x // f x = y} ≃ {a // G a (target y)}) :
    Function.Bijective f := by
  have unique (y : Y) : ∃! x, f x = y := by
    obtain ⟨a,ha,hu⟩ := h (target y) (ht y)
    let z := (coords y).symm ⟨a,ha⟩
    refine ⟨z.val,z.property,?_⟩
    intro x hx
    refine congrArg Subtype.val (show (⟨x,hx⟩ : {x // f x = y}) = z from ?_)
    apply (coords y).injective
    unfold z
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (hu _ ((coords y) ⟨x,hx⟩).property)
  exact ⟨fun x y e => (unique (f y)).unique e rfl, fun y => (unique y).exists⟩

theorem encoded_graph_iso {X Y : Scheme.{0}} {K R : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {n m : ℕ} (f : X ⟶ Y) (π : Y ⟶ Spec (.of K))
    [IsProper f] [IsReduced X] [IsIntegral Y]
    (normal : ∀ U : Y.Opens, IsAffineOpen U → Nonempty U → IsIntegrallyClosed Γ(Y,U))
    (c : R → K) (one : R) (target : Query R (Fin m)) (graph : Query R (Fin n ⊕ Fin m))
    (solver : Query R Empty → Bool)
    (correct : ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L],
      ∀ q, solver q = true ↔ Query.holds c q (Empty.elim : Empty → L))
    (base : ∀ y : Fin m → K, Query.holds c target y → ∃! x, Query.holds c graph (Sum.elim x y))
    (charts : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      let proj := fun g : {g : Spec (.of L) ⟶ X //
          g ≫ f ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K L))} =>
        (⟨g.val ≫ f, by rw [Category.assoc, g.property]⟩ :
          {g : Spec (.of L) ⟶ Y // g ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K L))})
      ∀ y, ∃ b : Fin m → L, Query.holds c target b ∧
        Nonempty ({x // proj x = y} ≃ {a // Query.holds c graph (Sum.elim a b)})) :
    IsIso f := by
  apply field_graph_iso f π normal
  intro L _ _ _
  choose b hb he using charts L
  exact encoded_bijective _ (Query.holds c target) (fun a b => Query.holds c graph (Sum.elim a b))
    (Query.transfer_unique c one target graph solver correct base) b hb (fun y => (he y).some)
end Q473Plus.Effect.Payload
