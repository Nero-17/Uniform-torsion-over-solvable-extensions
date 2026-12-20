import AtlasSection27Geo
import AtlasSectionProjective
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query CategoryTheory AlgebraicGeometry
variable {K L I : Type} [Field K] [Field L] [Algebra K L] {X : Scheme.{0}} [IsIntegral X]
variable {r p c : ℕ}
def Transition27.withPivots28 (t : Transition27 K r p c) (slot : I → Fin p)
    (j₀ : I) (idx : Fin r → I) : Transition27 K r p c :=
  { t with Z := fun _ => .var (.inl (slot j₀)), W := fun j => .var (.inl (slot (idx j))) }

theorem projectivePivots28 (g : X ⟶ projective I) (idx : Fin r → live g)
    (i : Fin r) (t : Transition27 K r p c) (slot : I → Fin p)
    (z : Fin c → L) {R : Type} [CommRing R] [Algebra L R]
    (x : Fin p → R) (φ : R →+* X.functionField)
    (coord : ∀ q : live g, φ (x (slot q.val)) = ratioGeneric g q (idx i)) :
    let a := fun v : Formula K (Fin p ⊕ Fin c) =>
      φ (chartExpression x (specializeGraphParameter z v))
    let u := t.withPivots28 slot (has_live g).some.val (fun j => (idx j).val)
    (∀ j, a (u.W j) ≠ 0) ∧
    (∀ j, (pivots g (idx j) : X.functionField) * a (u.W j) = a (u.Z j)) := by
  constructor
  · intro j
    change φ (x (slot (idx j).val)) ≠ 0
    rw [coord (idx j), projective_ratios]
    exact div_ne_zero (pivots g (idx i)).ne_zero (pivots g (idx j)).ne_zero
  · intro j
    change (pivots g (idx j) : X.functionField) * φ (x (slot (idx j).val)) =
      φ (x (slot (has_live g).some.val))
    rw [coord (idx j), coord (has_live g).some, projective_ratios]
    change (pivots g (idx j) : X.functionField) *
      ((pivots g (idx i) : X.functionField) / (pivots g (idx j) : X.functionField)) =
      (pivots g (idx i) : X.functionField)
    exact mul_div_cancel₀ _ (pivots g (idx j)).ne_zero
#print axioms projectivePivots28
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
