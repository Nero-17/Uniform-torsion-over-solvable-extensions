import s05_regtrace_formula
import s05_list_conditional

namespace Q473.OrderBasis1506
open Q473.CE74
noncomputable section

variable {I E A : Type*} [Fintype I] [DecidableEq I]
  [Ring E] [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A]

def table (b : Module.Basis I ℤ E) (i j k : I) : ℚ :=
  (b.repr (b i * b j) k : ℚ)

def gram (c : I → I → I → ℚ) : Matrix I I ℚ :=
  Matrix.of fun i j => ∑ k, ∑ l, c j k l * c i l k

def regular (a : Module.Basis I ℚ A) : Matrix I I ℚ :=
  Matrix.of fun i j => LinearMap.trace ℚ A (LinearMap.mul ℚ A (a i * a j))

variable (b : Module.Basis I ℤ E) (a : Module.Basis I ℚ A)
  (ι : E →+* A) (ha : ∀ i, a i = ι (b i))

include ha in
theorem coordinates (i j k : I) :
    a.repr (a i * a j) k = table b i j k := by
  have ex : (∑ t, b.repr (b i * b j) t • a t) = a i * a j := by
    simpa only [ha, map_sum, map_zsmul, map_mul] using
      congrArg ι (b.sum_repr (b i * b j))
  have h := congrArg (a.coord k) ex
  rw [map_sum] at h
  simp only [map_zsmul] at h
  simp only [Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, zsmul_eq_mul] at h
  simpa [table] using h.symm

include ha in
theorem passes_iff :
    List1506.passes (table b) (gram (table b)) ↔ (regular a).det ≠ 0 := by
  have eq : regular a = gram (table b) := by
    ext i j
    exact RegularTrace1506.regtrace_formula a (table b) (coordinates b a ι ha) i j
  rw [eq]
  exact ⟨fun h => h.2.2.2, fun h =>
    List1506.actual_passes b (table b) (gram (table b)) (fun _ _ _ => rfl) h⟩

end
end Q473.OrderBasis1506
