import Mathlib

noncomputable section
namespace Q473.PolarBridge

def halfIndices (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
  finSumFinEquiv.trans (finCongr (two_mul m).symm)

/-- The standard integral alternating form and its reductions in one fixed basis. -/
def symplecticForm (m : ℕ) (R : Type) [CommRing R] :
    (Fin (2 * m) → R) →+ (Fin (2 * m) → R) →+ R where
  toFun x := AddMonoidHom.mk' (fun y => ∑ i : Fin m,
    (x (halfIndices m (.inl i)) * y (halfIndices m (.inr i)) -
      x (halfIndices m (.inr i)) * y (halfIndices m (.inl i)))) (by
    intro y z
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply, mul_add]
    abel)
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    simp
  map_add' := by
    intro x y
    apply AddMonoidHom.ext
    intro z
    simp only [AddMonoidHom.add_apply, AddMonoidHom.mk'_apply, Pi.add_apply, add_mul]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    abel

theorem symplecticForm_apply (m : ℕ) (R : Type) [CommRing R] (x y : Fin (2 * m) → R) :
    symplecticForm m R x y =
      ∑ i : Fin m, (x (halfIndices m (.inl i)) * y (halfIndices m (.inr i)) -
        x (halfIndices m (.inr i)) * y (halfIndices m (.inl i))) := rfl

theorem symplecticForm_one {m : ℕ} (hm : 0 < m) (R : Type) [CommRing R] :
    ∃ x y, symplecticForm m R x y = 1 := by
  let j : Fin m := ⟨0, hm⟩
  refine ⟨fun i => if i = halfIndices m (.inl j) then 1 else 0,
    fun i => if i = halfIndices m (.inr j) then 1 else 0, ?_⟩
  simp [symplecticForm_apply]

theorem symplecticForm_cast (m : ℕ) (R : Type) [CommRing R] (x y : Fin (2 * m) → ℤ) :
    symplecticForm m R (fun i => (x i : R)) (fun i => (y i : R)) =
      (symplecticForm m ℤ x y : R) := by
  simp [symplecticForm_apply]

end Q473.PolarBridge
end
