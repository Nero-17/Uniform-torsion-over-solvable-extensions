import AtlasSection27Geo
import AtlasSectionProjective
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query CategoryTheory AlgebraicGeometry
variable {K L I : Type} [Field K] [Field L] [Algebra K L]
    {X : Scheme.{0}} [IsIntegral X] {r p c : ℕ}

def Transition27.anchor28 (t : Transition27 K r p c)
    (slot : I → Fin p) (idx : Fin r → I) : Transition27 K r p c :=
  { t with
    Z := fun _ => .coeff 1
    W := fun j => .var (.inl (slot (idx j))) }

theorem projectiveAnchor28 (g : X ⟶ projective I)
    (idx : Fin r → live g) (k : live g)
    (t : Transition27 K r p c) (slot : I → Fin p)
    (z : Fin c → L) {R : Type} [CommRing R] [Algebra L R]
    (x : Fin p → R) (φ : R →+* X.functionField)
    (coord : ∀ q : live g, φ (x (slot q.val)) = ratioGeneric g q k) :
    let a := fun v : Formula K (Fin p ⊕ Fin c) =>
      φ (chartExpression x (specializeGraphParameter z v))
    let u := t.anchor28 slot (fun j => (idx j).val)
    (∀ j, a (u.W j) ≠ 0) ∧
    (∀ j, (pivots g (idx j) : X.functionField) * a (u.W j) =
      (pivots g k : X.functionField)) ∧
    (∀ j, ((pivots g (idx j) : X.functionField) /
      (pivots g k : X.functionField)) * a (u.W j) = a (u.Z j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    change φ (x (slot (idx j).val)) ≠ 0
    rw [coord (idx j), projective_ratios]
    exact div_ne_zero (pivots g k).ne_zero (pivots g (idx j)).ne_zero
  · intro j
    change (pivots g (idx j) : X.functionField) *
      φ (x (slot (idx j).val)) = (pivots g k : X.functionField)
    rw [coord (idx j), projective_ratios, mul_comm]
    exact div_mul_cancel₀ _ (pivots g (idx j)).ne_zero
  · intro j
    simp only [Transition27.anchor28, specializeGraphParameter,
      chartExpression, map_one]
    rw [coord (idx j), projective_ratios]
    rw [div_mul_eq_mul_div, mul_comm, div_mul_cancel₀ _ (pivots g (idx j)).ne_zero,
      div_self (pivots g k).ne_zero]

theorem crossScale28 {F : Type} [Field F]
    (P Q H T : Fin r → F) (e : ℕ) (i : Fin r)
    (s : F) (hs : s ≠ 0) :
    (∀ j, P j * (H j * s) * T j ^ e * Q i =
      P i * (H i * s) * Q j) ↔
    (∀ j, P j * H j * T j ^ e * Q i = P i * H i * Q j) := by
  apply forall_congr'
  intro j
  have lhs : P j * (H j * s) * T j ^ e * Q i =
      P j * H j * T j ^ e * Q i * s := by ac_rfl
  have rhs : P i * (H i * s) * Q j =
      P i * H i * Q j * s := by ac_rfl
  rw [lhs, rhs, mul_left_inj' hs]

#print axioms projectiveAnchor28
#print axioms crossScale28
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
