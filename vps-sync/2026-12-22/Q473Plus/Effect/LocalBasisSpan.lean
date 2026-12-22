import Q473Plus.Effect.GenericLocalGlue
import Q473Plus.Effect.ImageRing
namespace Q473Plus.Effect.Degree
open AlgebraicGeometry CategoryTheory Q473Plus.Effect.Payload
theorem local_basis_span {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k]
    (π : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) [Nonempty U]
    {V I : Type} [AddCommGroup V] [Module X.functionField V] [Finite I]
    (b : Module.Basis I X.functionField V) (v : V) :
    letI := baseField π
    (∀ x ∈ U, ∃ (W : X.Opens) (_ : x ∈ W) (_ : W ≤ U) (_ : Nonempty W),
      v ∈ Submodule.span (imageRing π W).toSubring (Set.range b)) →
    v ∈ Submodule.span (imageRing π U).toSubring (Set.range b) := by
  classical
  let := baseField π
  intro loc
  let := Fintype.ofFinite I
  have hu : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  have coord (A : Subring X.functionField) (i : I)
      (hv : v ∈ Submodule.span A (Set.range b)) : b.coord i v ∈ A := by
    clear loc
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      by_cases e : j = i
      · subst j; simp [Module.Basis.coord_apply]
      · simp [Module.Basis.coord_apply,Ne.symm e]
    | zero => rw [map_zero]; exact A.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact A.add_mem hx hy
    | smul a y _ ih =>
      change b.coord i ((a : X.functionField) • y) ∈ A
      rw [map_smul,smul_eq_mul]
      exact A.mul_mem a.property ih
  have all (i : I) : b.coord i v ∈ (imageRing π U).toSubring := by
    obtain ⟨s,hs⟩ := generic_local_glue U hu (b.coord i v) (by
      intro x hx
      obtain ⟨W,hxW,hWU,ne,hv⟩ := loc x hx
      have hw : genericPoint X ∈ W :=
        ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr (by simpa using ne)
      obtain ⟨r,hr⟩ := coord (imageRing π W).toSubring i hv
      exact ⟨W,hxW,hWU,hw,r,hr⟩)
    exact ⟨s,hs⟩
  rw [← b.sum_repr v]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ (⟨_,all i⟩ : (imageRing π U).toSubring)
    (Submodule.subset_span (Set.mem_range_self i))
#print axioms local_basis_span
end Q473Plus.Effect.Degree
