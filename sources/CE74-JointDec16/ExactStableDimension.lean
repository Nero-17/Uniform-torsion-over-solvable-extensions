import Q473Plus.CompactTheorem
import Q473Plus.Exact.CoreSimple

namespace Q473Plus.Exact
open Matrix Module
open scoped Classical

variable {m p : ℕ} [Fact p.Prime]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℤ_[p])) [CompactSpace H]

set_option maxHeartbeats 1200000 in
theorem core_finrank_of_simple_coordinates {J : Type} [Fintype J]
    (W : J → Submodule ℚ_[p] (Fin m → ℚ_[p]))
    (simple : ∀ j, simpleUnder (rationalAction H) ⊤ (W j))
    (e : (Fin m → ℚ_[p]) ≃ₗ[ℚ_[p]] (∀ j, W j))
    (equiv : ∀ g x j, (e (rationalAction H g x) j).val =
      rationalAction H g (e x j).val) :
    finrank ℚ_[p] (coreSpace H) =
      ∑ j, if _ : Group.IsSolvable (residualImage H (W j) (simple j).2.1)
        then finrank ℚ_[p] (W j) else 0 := by
  classical
  let P := fun j => Group.IsSolvable (residualImage H (W j) (simple j).2.1)
  have vanish (x : coreSpace H) (j : J) (hj : ¬ P j) : e x.val j = 0 := by
    have hx : (e x.val j).val ∈ coreSpace H := by
      intro g hg
      rw [← equiv, x.property g hg]
    have hs : stableUnder (rationalAction H) ⊤ (W j ⊓ coreSpace H) := by
      rintro g hg _ ⟨y,hy,rfl⟩
      exact ⟨(simple j).2.1 g hg ⟨y,hy.1,rfl⟩, core_stable H g hg ⟨y,hy.2,rfl⟩⟩
    by_contra hn
    have ne : W j ⊓ coreSpace H ≠ ⊥ := by
      intro h
      have mem : (e x.val j).val ∈ W j ⊓ coreSpace H := ⟨(e x.val j).property,hx⟩
      rw [h] at mem
      exact hn (Subtype.ext mem)
    have le := (simple j).2.2 _ inf_le_left ne hs
    apply hj
    apply (constituent_solvable H (W j) (simple j).2.1).mp
    intro g hg y hy
    exact (le hy).2 g hg
  let f : coreSpace H →ₗ[ℚ_[p]] (∀ j : {j // P j}, W j.val) :=
    { toFun := fun x j => e x.val j.val
      map_add' := by intro x y; ext j; simp
      map_smul' := by intro c x; ext j; simp }
  have inj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply e.injective
    funext j
    by_cases hj : P j
    · exact congrFun h ⟨j,hj⟩
    · rw [vanish x j hj, vanish y j hj]
  have surj : Function.Surjective f := by
    intro y
    let z : ∀ j, W j := fun j => if h : P j then y ⟨j,h⟩ else 0
    have hz : e.symm z ∈ coreSpace H := by
      intro g hg
      apply e.injective
      funext j
      apply Subtype.ext
      rw [equiv, e.apply_symm_apply]
      by_cases hj : P j
      · exact (constituent_solvable H (W j) (simple j).2.1).mpr hj g hg _ (z j).property
      · simp [z,hj]
    refine ⟨⟨e.symm z,hz⟩,?_⟩
    funext j
    change e (e.symm z) j.val = y j
    rw [e.apply_symm_apply]
    simp [z,j.property]
  rw [(LinearEquiv.ofBijective f ⟨inj,surj⟩).finrank_eq, Module.finrank_pi_fintype]
  change (∑ j : {j // P j}, finrank ℚ_[p] (W j.val)) =
    ∑ j, if _ : P j then finrank ℚ_[p] (W j) else 0
  calc
    _ = ∑ j ∈ Finset.univ.filter P, finrank ℚ_[p] (W j) := by
      apply Finset.sum_bij (fun j _ => j.val)
      · intro j _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩
      · intro i _ j _ h
        exact Subtype.ext h
      · intro j hj
        exact ⟨⟨j,(Finset.mem_filter.mp hj).2⟩,Finset.mem_univ _,rfl⟩
      · intro j _
        rfl
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : Group.IsSolvable (residualImage H (W j) (simple j).2.1) <;> simp [P,hj]

#print axioms core_finrank_of_simple_coordinates

end Q473Plus.Exact

