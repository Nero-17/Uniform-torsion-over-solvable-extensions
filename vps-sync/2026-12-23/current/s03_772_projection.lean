import Mathlib

namespace Q473.Projection772

variable {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, Group (G i)]
  {D : Type*} [Group D]

def coordinate (i : ι) : (∀ j, G j) →* G i where
  toFun x := x i
  map_one' := rfl
  map_mul' _ _ := rfl

def restricted (S : Finset ι) (U : ∀ i, Subgroup (G i)) : Subgroup (∀ i, G i) where
  carrier := {x | ∀ i ∈ S, x i ∈ U i}
  one_mem' := fun i _ => (U i).one_mem
  mul_mem' := fun hx hy i hi => (U i).mul_mem (hx i hi) (hy i hi)
  inv_mem' := fun hx i hi => (U i).inv_mem (hx i hi)

theorem exact_projections (S : Finset ι) (U : ∀ i, Subgroup (G i))
    (χ : (∀ i, G i) →* D)
    (kill : ∀ i ∈ S, ∀ x ∈ U i, χ (Pi.mulSingle i x) = 1) :
    ∀ i ∈ S, (restricted S U ⊓ χ.ker).map (coordinate i) = U i := by
  intro i hi
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact hy.1 i hi
  · intro x hx
    refine ⟨Pi.mulSingle i x, ⟨?_, kill i hi x hx⟩, ?_⟩
    · intro j hj
      by_cases h : j = i
      · subst j
        simpa using hx
      · simpa [Pi.mulSingle_eq_of_ne h] using (U j).one_mem
    · change Pi.mulSingle i x i = x
      simp

end Q473.Projection772
