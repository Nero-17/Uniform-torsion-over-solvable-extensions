import Mathlib

namespace Q473.CE74.Pair2727B
open Polynomial
noncomputable section

variable {R I : Type*} [CommRing R] [IsDomain R] [Fintype I]

def entries (x : I → R) : Multiset R := Finset.univ.val.map x

def encode (x : I → R) : R[X] :=
  ((entries x).map fun a => X - C a).prod

theorem recover (x : I → R) : (encode x).roots = entries x :=
  roots_multiset_prod_X_sub_C _

theorem recover_coeff (x y : I → R)
    (h : ∀ n, (encode x).coeff n = (encode y).coeff n) :
    entries x = entries y := by
  rw [← recover, ← recover y, show encode x = encode y from Polynomial.ext h]

theorem finite_fiber (p : R[X]) : {x : I → R | encode x = p}.Finite := by
  classical
  let f : (I → ↥p.roots.toFinset) → I → R := fun g i => (g i).val
  apply (Set.finite_range f).subset
  intro x hx
  change encode x = p at hx
  have hm (i : I) : x i ∈ p.roots.toFinset := by
    rw [← hx, recover, Multiset.mem_toFinset]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ i), rfl⟩
  exact ⟨fun i => ⟨x i, hm i⟩, rfl⟩

/-- Over the coefficient function field F, adjoining the ordered roots
does not increase the transcendence degree over the ground field K. -/
theorem image_dimension (K F L : Type) [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra F L] (p : F[X])
    [Algebra K (IntermediateField.adjoin F (p.rootSet L))]
    [IsScalarTower K F (IntermediateField.adjoin F (p.rootSet L))] :
    Algebra.trdeg K (IntermediateField.adjoin F (p.rootSet L)) =
      Algebra.trdeg K F := by
  have h : Algebra.IsAlgebraic F (IntermediateField.adjoin F (p.rootSet L)) := by
    apply IntermediateField.isAlgebraic_adjoin
    intro x hx
    by_cases hp : p = 0
    · subst p
      simp at hx
    exact IsAlgebraic.isIntegral ⟨p, hp, (mem_rootSet'.mp hx).2⟩
  rw [← trdeg_add_eq K F, trdeg_eq_zero_iff.2 h, add_zero]

end
end Q473.CE74.Pair2727B
