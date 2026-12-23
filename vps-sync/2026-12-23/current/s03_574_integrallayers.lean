import Mathlib

namespace Q473.IntegralLayers574

open Matrix
open scoped commutatorElement
variable {n ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
abbrev Mat (n ℓ : ℕ) [Fact ℓ.Prime] := Matrix (Fin n) (Fin n) (PadicInt ℓ)

noncomputable def elem {i j : Fin n} (h : i ≠ j) (a : PadicInt ℓ) : (Mat n ℓ)ˣ where
  val := 1 + single i j a
  inv := 1 - single i j a
  val_inv := by
    rw [add_mul, one_mul, mul_sub, mul_one, single_mul_single_of_ne _ _ _ _ h.symm]
    abel
  inv_val := by
    rw [sub_mul, one_mul, mul_add, mul_one, single_mul_single_of_ne _ _ _ _ h.symm]
    abel

theorem elem_add {i j : Fin n} (h : i ≠ j) (a b : PadicInt ℓ) :
    elem h (a+b) = elem h a * elem h b := by
  apply Units.ext
  change 1 + single i j (a+b) = (1 + single i j a) * (1 + single i j b)
  rw [add_mul, one_mul, mul_add, mul_one, single_mul_single_of_ne _ _ _ _ h.symm]
  have ha : single i j (a+b) = single i j a + single i j b := by
    ext u v
    simp only [single_apply, Matrix.add_apply]
    split_ifs <;> simp
  rw [ha]
  abel

theorem elem_comm {i j k : Fin n} (ij : i ≠ j) (ik : i ≠ k) (kj : k ≠ j)
    (a b : PadicInt ℓ) :
    ⁅elem ik a, elem kj b⁆ = elem ij (a*b) := by
  suffices eq : ⁅elem ik a, elem kj b⁆ * (elem kj b * elem ik a) =
      elem ij (a*b) * (elem kj b * elem ik a) from mul_right_cancel eq
  rw [show ⁅elem ik a, elem kj b⁆ * (elem kj b * elem ik a) = elem ik a * elem kj b by
    rw [commutatorElement_def]; group]
  apply Units.ext
  change (1 + single i k a) * (1 + single k j b) =
    (1 + single i j (a*b)) * ((1 + single k j b) * (1 + single i k a))
  have ba : single k j b * single i k a = 0 := single_mul_single_of_ne _ _ _ _ ij.symm _
  have ca : single i j (a*b) * single i k a = 0 := single_mul_single_of_ne _ _ _ _ ij.symm _
  have cb : single i j (a*b) * single k j b = 0 := single_mul_single_of_ne _ _ _ _ kj.symm _
  have ab : single i k a * single k j b = single i j (a*b) := by
    ext u v
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · by_cases hu : i = u <;> by_cases hv : j = v <;> simp [single_apply, hu, hv]
    · intro z _ hz
      simp [single_apply, Ne.symm hz]
    · simp
  simp only [add_mul, mul_add, one_mul, mul_one, ba, ca, cb, ab, mul_zero]
  abel

variable [TopologicalSpace G] [IsTopologicalGroup G]

def D (H : Subgroup G) : ℕ → Subgroup G
  | 0 => H
  | h+1 => ⁅D H h, D H h⁆.topologicalClosure

def Has (ρ : G →* (Mat n ℓ)ˣ) (H : Subgroup G) (I : Ideal (PadicInt ℓ)) : Prop :=
  ∀ ⦃i j : Fin n⦄ (h : i ≠ j) (a : PadicInt ℓ), a ∈ I → elem h a ∈ H.map ρ

theorem layers (ρ : G →* (Mat n ℓ)ˣ) (H : Subgroup G) (hn : 2 < n)
    (I : Ideal (PadicInt ℓ)) (base : Has ρ H I) (h : ℕ) :
    Has ρ (D H h) (I ^ (2^h)) := by
  induction h with
  | zero => simpa [D] using base
  | succ h ih =>
    rw [pow_succ, pow_mul, sq]
    intro i j ij a ha
    obtain ⟨k, ki, kj⟩ := Fin.exists_ne_and_ne_of_two_lt i j hn
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy
      obtain ⟨u, hu, eu⟩ := ih ki.symm x hx
      obtain ⟨v, hv, ev⟩ := ih kj y hy
      refine ⟨⁅u,v⁆, Subgroup.le_topologicalClosure _
        (Subgroup.commutator_mem_commutator hu hv), ?_⟩
      rw [← elem_comm ij ki.symm kj, commutatorElement_def, commutatorElement_def]
      simp only [map_mul, map_inv, eu, ev]
    · intro x y hx hy
      rw [elem_add]
      exact (Subgroup.map ρ (D H (h+1))).mul_mem hx hy

def generators (n : ℕ) (I : Ideal (PadicInt ℓ)) : Set (Mat n ℓ)ˣ :=
  {u | ∃ (i j : Fin n) (h : i ≠ j) (a : PadicInt ℓ), a ∈ I ∧ elem h a = u}

theorem generated (ρ : G →* (Mat n ℓ)ˣ) (H : Subgroup G) (hn : 2 < n)
    (I : Ideal (PadicInt ℓ)) (base : Has ρ H I) (h : ℕ) :
    Subgroup.closure (generators n (I ^ (2^h))) ≤ (D H h).map ρ := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,j,ij,a,ha,rfl⟩
  exact layers ρ H hn I base h ij a ha

theorem full (ρ : G →* (Mat n ℓ)ˣ) (H : Subgroup G) (hn : 2 < n)
    (base : Has ρ H ⊤) (h : ℕ) :
    Has ρ (D H h) ⊤ ∧ Subgroup.closure (generators n ⊤) ≤ (D H h).map ρ := by
  have ht : (⊤ : Ideal (PadicInt ℓ)) ^ (2^h) = ⊤ := by
    rw [← Ideal.one_eq_top, one_pow]
  constructor
  · simpa only [ht] using layers ρ H hn ⊤ base h
  · simpa only [ht] using generated ρ H hn ⊤ base h

end Q473.IntegralLayers574
