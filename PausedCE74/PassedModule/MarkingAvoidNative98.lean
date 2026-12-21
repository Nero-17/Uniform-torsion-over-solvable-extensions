import Mathlib
namespace Q473Plus.Lie.Grid.Model
open MvPolynomial
variable {F E : Type} [Group F] [Fintype F] [Field E] [Infinite E]

theorem marking_avoid98 {ι R D : Type} [Fintype ι] [CommRing R] [CommRing D] [IsDomain D]
    (c : E →+* R) (I : Ideal R) (φ : ι → R →+* D)
    (available : ∀ i, ∃ b ∈ I, φ i b ≠ 0) :
    ∃ a ∈ I, ∀ i, φ i a ≠ 0 := by
  classical
  suffices h : ∀ s : Finset ι, ∃ a ∈ I, ∀ i ∈ s, φ i a ≠ 0 by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,I.zero_mem,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,ha,good⟩ := ih
    obtain ⟨b,hb,nz⟩ := available i
    let bad (j : ι) := {t : E | φ j b ≠ 0 ∧ φ j (a + c t * b) = 0}
    have fin (j : ι) : (bad j).Finite := by
      apply Set.Subsingleton.finite
      intro x hx y hy
      have eq := hx.2.trans hy.2.symm
      rw [map_add,map_add,map_mul,map_mul] at eq
      exact ((φ j).comp c).injective (mul_right_cancel₀ hx.1 (add_left_cancel eq))
    obtain ⟨t,ht⟩ := (Set.finite_iUnion fin).exists_notMem
    refine ⟨a + c t * b,I.add_mem ha (I.mul_mem_left _ hb),?_⟩
    intro j hj eq
    by_cases z : φ j b = 0
    · have mem : j ∈ s := (Finset.mem_insert.mp hj).resolve_left (fun e => nz (e ▸ z))
      exact good j mem (by simpa only [map_add,map_mul,z,mul_zero,add_zero] using eq)
    · exact ht (Set.mem_iUnion.mpr ⟨j,z,eq⟩)

#print axioms marking_avoid98
end Q473Plus.Lie.Grid.Model
