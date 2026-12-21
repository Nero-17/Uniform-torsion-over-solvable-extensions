import Tate84G7

namespace Q473Plus.Regular80F7
open scoped Classical

variable {k L G : Type} [Field k] [Field L] [Algebra k L] [Group G]

theorem avoid90H7 [Infinite k] (V : Submodule k (G → L))
    (s : Finset G) (sep : ∀ g ∈ s, ∃ w ∈ V, w g ≠ w 1) :
    ∃ v ∈ V, ∀ g ∈ s, v g ≠ v 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, V.zero_mem, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨v, hv, good⟩ := ih (fun g hg => sep g (Finset.mem_insert_of_mem hg))
    obtain ⟨w, hw, wa⟩ := sep a (Finset.mem_insert_self _ _)
    let bad : G → L := fun g => (v 1 - v g) / (w g - w 1)
    have inf : (Set.range (algebraMap k L)).Infinite :=
      Set.infinite_range_of_injective (algebraMap k L).injective
    have ex : ∃ t : k, algebraMap k L t ∉ bad '' (↑(insert a s : Finset G) : Set G) := by
      by_contra! h
      apply inf
      apply (((insert a s : Finset G).finite_toSet).image bad).subset
      rintro _ ⟨t, rfl⟩
      exact h t
    obtain ⟨t, ht⟩ := ex
    refine ⟨v + t • w, V.add_mem hv (V.smul_mem t hw), ?_⟩
    intro g hg eq
    change v g + t • w g = v 1 + t • w 1 at eq
    rw [Algebra.smul_def, Algebra.smul_def] at eq
    by_cases he : w g = w 1
    · rw [he] at eq
      rcases Finset.mem_insert.mp hg with h | h
      · exact wa (h ▸ he)
      · exact good g h (add_right_cancel eq)
    · apply ht
      refine ⟨g, hg, ?_⟩
      change (v 1 - v g) / (w g - w 1) = algebraMap k L t
      apply (div_eq_iff (sub_ne_zero.mpr he)).mpr
      rw [mul_sub]
      linear_combination -eq

theorem twistFree90H7 [Infinite k] [Finite G] (V : Submodule k (G → L))
    (split : Submodule.span L (V : Set (G → L)) = ⊤) :
    ∃ v ∈ V, evalPoint84 L G v ∈ freeOpen84 L G := by
  letI := Fintype.ofFinite G
  have sep (g : G) (hg : g ≠ 1) : ∃ w ∈ V, w g ≠ w 1 := by
    by_contra! h
    let D : (G → L) →ₗ[L] L := {
      toFun := fun v => v g - v 1
      map_add' := by intro x y; simp only [Pi.add_apply]; abel
      map_smul' := by intro c x; simp only [Pi.smul_apply, RingHom.id_apply, smul_sub] }
    have le : Submodule.span L (V : Set (G → L)) ≤ LinearMap.ker D := by
      apply Submodule.span_le.mpr
      intro w hw
      change w g - w 1 = 0
      exact sub_eq_zero.mpr (h w hw)
    rw [split] at le
    have he := le (show unitVector L G ∈ (⊤ : Submodule L (G → L)) from Submodule.mem_top)
    change unitVector L G g - unitVector L G 1 = 0 at he
    simp [unitVector, hg] at he
  obtain ⟨v, hv, good⟩ := avoid90H7 V (Finset.univ.erase 1)
    (fun g hg => sep g (Finset.mem_erase.mp hg).1)
  refine ⟨v, hv, (evalPoint84_mem L G v).mpr ?_⟩
  intro g h
  by_contra hg
  apply good g (Finset.mem_erase.mpr ⟨hg, Finset.mem_univ _⟩)
  have he := congrFun h g
  change v (g * g⁻¹) = v g at he
  rw [mul_inv_cancel] at he
  exact he.symm

end Q473Plus.Regular80F7


