import Mathlib

namespace Q473.CE74.Rows2309

theorem character_rows {K E G : Type*} [Field K] [Field E] [Algebra K E]
    {n : ℕ} (A : G → Matrix (Fin n) (Fin n) K) (χ : G → E)
    (v : Fin n → E) (_hn : v ≠ 0)
    (hv : ∀ g, ((A g).map (algebraMap K E)).mulVec v = χ g • v) :
    let L := IntermediateField.adjoin K (Set.range χ)
    let ψ : G → L := fun g =>
      ⟨χ g, IntermediateField.subset_adjoin K _ (Set.mem_range_self g)⟩
    let row : G × Fin n → Fin n → L := fun r j =>
      algebraMap K L (A r.1 r.2 j) - (if j = r.2 then ψ r.1 else 0)
    (∀ r, ∑ j, row r j • v j = 0) ∧
      ∀ y : Fin n → L, (∀ r, ∑ j, row r j * y j = 0) ↔
        ∀ g, ((A g).map (algebraMap K L)).mulVec y = ψ g • y := by
  intro L ψ row
  constructor
  · rintro ⟨g, i⟩
    have diag : (∑ j, (if j = i then ψ g else 0) • v j) = ψ g • v i := by
      simp [ite_smul]
    simp only [row, sub_smul, Finset.sum_sub_distrib, diag]
    apply sub_eq_zero.mpr
    exact congrFun (hv g) i
  · intro y
    have eq (g : G) (i : Fin n) :
        (∑ j, row (g, i) j * y j) = 0 ↔
          ((A g).map (algebraMap K L)).mulVec y i = (ψ g • y) i := by
      have diag : (∑ j, (if j = i then ψ g else 0) * y j) = ψ g * y i := by
        simp [ite_mul]
      simp only [row, sub_mul, Finset.sum_sub_distrib, diag, sub_eq_zero]
      exact Iff.rfl
    constructor
    · intro h g
      funext i
      exact (eq g i).mp (h (g,i))
    · rintro h ⟨g,i⟩
      exact (eq g i).mpr (congrFun (h g) i)

end Q473.CE74.Rows2309
