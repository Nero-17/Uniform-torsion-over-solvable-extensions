import Mathlib

namespace Q473.BiFractionCharts968
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
  (A B : Subalgebra k E)

private theorem clearFinite
    (frac : ∀ z : E, ∃ a d : A, d ≠ 0 ∧ (a : E) = (d : E) * z)
    (T : Finset B) :
    ∃ d : A, d ≠ 0 ∧ ∀ t ∈ T, (d : E) * (t : E) ∈ A := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | @insert x T _ ih =>
    obtain ⟨d, hd, ht⟩ := ih
    obtain ⟨a, b, hb, ha⟩ := frac x
    refine ⟨d * b, mul_ne_zero hd hb, ?_⟩
    intro t h
    change (d : E) * (b : E) * (t : E) ∈ A
    rcases Finset.mem_insert.mp h with rfl | h
    · rw [mul_assoc, ← ha]
      exact A.mul_mem d.property a.property
    · rw [mul_comm (d : E), mul_assoc]
      exact A.mul_mem b.property (ht t h)

private theorem oneSide
    (frac : ∀ z : E, ∃ a d : A, d ≠ 0 ∧ (a : E) = (d : E) * z)
    (T : Finset B) (gen : Algebra.adjoin k (T : Set B) = ⊤) :
    ∃ d : A, d ≠ 0 ∧ B ≤ A ⊔ Algebra.adjoin k ({(d : E)⁻¹} : Set E) := by
  obtain ⟨d, hd, ht⟩ := clearFinite A B frac T
  let U := A ⊔ Algebra.adjoin k ({(d : E)⁻¹} : Set E)
  have hA : A ≤ U := le_sup_left
  have hI : Algebra.adjoin k ({(d : E)⁻¹} : Set E) ≤ U := le_sup_right
  have hi : (d : E)⁻¹ ∈ U := hI (Algebra.subset_adjoin (Set.mem_singleton _))
  have hn : (d : E) ≠ 0 := fun h => hd (Subtype.ext h)
  have h : Algebra.adjoin k (T : Set B) ≤ U.comap B.val := by
    apply Algebra.adjoin_le
    intro t hmem
    change (t : E) ∈ U
    simpa only [← mul_assoc, inv_mul_cancel₀ hn, one_mul] using
      U.mul_mem hi (hA (ht t hmem))
  rw [gen] at h
  refine ⟨d, hd, ?_⟩
  intro x hx
  exact h (show (⟨x, hx⟩ : B) ∈ (⊤ : Subalgebra k B) from trivial)

theorem biFractionCharts
    (fa : ∀ z : E, ∃ a d : A, d ≠ 0 ∧ (a : E) = (d : E) * z)
    (fb : ∀ z : E, ∃ b d : B, d ≠ 0 ∧ (b : E) = (d : E) * z)
    (S : Finset A) (T : Finset B)
    (hs : Algebra.adjoin k (S : Set A) = ⊤)
    (ht : Algebra.adjoin k (T : Set B) = ⊤) :
    ∃ (a : A) (b : B), a ≠ 0 ∧ b ≠ 0 ∧
      let X := Algebra.adjoin k ({(a : E)⁻¹} : Set E)
      let Y := Algebra.adjoin k ({(b : E)⁻¹} : Set E)
      B ≤ A ⊔ X ∧ A ≤ B ⊔ Y ∧ (A ⊔ X) ⊔ Y = (B ⊔ Y) ⊔ X := by
  obtain ⟨a, ha, hB⟩ := oneSide A B fa T ht
  obtain ⟨b, hb, hA⟩ := oneSide B A fb S hs
  refine ⟨a, b, ha, hb, hB, hA, le_antisymm ?_ ?_⟩
  · exact sup_le (sup_le (hA.trans le_sup_left) le_sup_right)
      (le_sup_right.trans le_sup_left)
  · exact sup_le (sup_le (hB.trans le_sup_left) le_sup_right)
      (le_sup_right.trans le_sup_left)

end Q473.BiFractionCharts968
