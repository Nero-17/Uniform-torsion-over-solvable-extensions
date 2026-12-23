import s03_772_projection

namespace Q473.Projection772

variable {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, Group (G i)]
  {D : Type*} [Group D]

theorem outside_commutator (S : Finset ι) (U : ∀ i, Subgroup (G i))
    (χ : (∀ i, G i) →* D) (hD : Nat.card D = 2)
    (i : ι) (hi : i ∉ S) (x y : G i) :
    Pi.mulSingle i (x * y * x⁻¹ * y⁻¹) ∈ restricted S U ⊓ χ.ker ∧
    x * y * x⁻¹ * y⁻¹ ∈ (restricted S U ⊓ χ.ker).map (coordinate i) := by
  have comm : ∀ a b : D, a * b = b * a := by
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    letI : IsCyclic D := isCyclic_of_prime_card hD
    letI : CommGroup D := IsCyclic.commGroup
    exact fun a b => mul_comm a b
  let X : ∀ j, G j := Pi.mulSingle i x
  let Y : ∀ j, G j := Pi.mulSingle i y
  have e : Pi.mulSingle i (x * y * x⁻¹ * y⁻¹) = X * Y * X⁻¹ * Y⁻¹ := by
    funext j
    by_cases h : j = i
    · subst j
      simp [X, Y]
    · simp [X, Y, Pi.mulSingle_eq_of_ne h]
  have hm : Pi.mulSingle i (x * y * x⁻¹ * y⁻¹) ∈ restricted S U ⊓ χ.ker := by
    constructor
    · intro j hj
      have h : j ≠ i := fun hj' => hi (hj' ▸ hj)
      simpa [Pi.mulSingle_eq_of_ne h] using (U j).one_mem
    · change χ (Pi.mulSingle i (x * y * x⁻¹ * y⁻¹)) = 1
      rw [e, map_mul, map_mul, map_mul, map_inv, map_inv, comm (χ X) (χ Y),
        mul_assoc (χ Y) (χ X), mul_inv_cancel, mul_one, mul_inv_cancel]
  refine ⟨hm, _, hm, ?_⟩
  change Pi.mulSingle i (x * y * x⁻¹ * y⁻¹) i = _
  simp

#print axioms outside_commutator
end Q473.Projection772
