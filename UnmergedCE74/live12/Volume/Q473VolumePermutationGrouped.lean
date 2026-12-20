import Q473VolumePermutationCycles
import Q473VolumeGroupedRank

namespace Q473Plus.Cad
open scoped Classical

open Fin.CommRing in
theorem volume_permutation_grouped_coordinates {D C : Type} [Fintype D]
    (σ : Equiv.Perm D) (e : C → ℕ) [∀ c, NeZero (e c)] :
    ∃ (I : Type) (_ : Fintype I) (period : I → ℕ),
      ∀ branch : I → C, (∀ i, period i = e (branch i)) →
      ∃ cycles : (Σ c, {i // branch i = c} × Fin (e c)) ≃ D,
        (∀ c a j, σ (cycles ⟨c,a,j⟩) = cycles ⟨c,a,j+1⟩) ∧
        ∀ c, (∀ i, branch i ≠ c) → Fintype.card {i // branch i = c} = 0 := by
  obtain ⟨I, fi, period, nz, E, step, _⟩ := volume_permutation_actual_cycles σ
  refine ⟨I, fi, period, ?_⟩
  intro branch hp
  have eq : period = fun i => e (branch i) := funext hp
  subst period
  let a : (Σ c, {i // branch i = c} × Fin (e c)) ≃
      (Σ i, Fin (e (branch i)) × Fin 1) :=
    { toFun := fun x => ⟨x.2.1.val, Fin.cast (congrArg e x.2.1.property.symm) x.2.2, 0⟩
      invFun := fun y => ⟨branch y.1, ⟨y.1,rfl⟩, y.2.1⟩
      left_inv := by
        rintro ⟨c,⟨i,h⟩,j⟩
        subst c
        rfl
      right_inv := by
        rintro ⟨i,j,k⟩
        have hk : k = 0 := Subsingleton.elim _ _
        subst k
        rfl }
  refine ⟨a.trans E, ?_, ?_⟩
  · rintro c ⟨i,h⟩ j
    subst c
    exact step i j 0
  · intro c hc
    letI : IsEmpty {i // branch i = c} := ⟨fun i => hc i.val i.property⟩
    exact Fintype.card_eq_zero

end Q473Plus.Cad
