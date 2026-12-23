import Mathlib

namespace Q473.TraceExtend17641
open scoped TensorProduct

variable {K L V I : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Fintype I] [DecidableEq I]

theorem product_change (f g : Module.End K V) :
    f.baseChange L * g.baseChange L = (f * g).baseChange L := by
  rw [LinearMap.baseChange_mul]

theorem trace_extend (e d : I → Module.End K V)
    (hd : ∀ j, d j ∈ Submodule.span K (Set.range e))
    (dual : ∀ i j, LinearMap.trace K V (e i * d j) = if i = j then 1 else 0)
    (x : Module.End L (L ⊗[K] V))
    (hx : x ∈ Submodule.span L (Set.range fun i => (e i).baseChange L))
    (ann : ∀ b ∈ Submodule.span L (Set.range fun i => (e i).baseChange L),
      LinearMap.trace L (L ⊗[K] V) (x * b) = 0) : x = 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp hx
  have vanish (k : I) :
      ∑ i, c i * algebraMap K L (LinearMap.trace K V (e i * e k)) = 0 := by
    have h := ann ((e k).baseChange L) (Submodule.subset_span ⟨k, rfl⟩)
    simpa only [Finset.sum_mul, smul_mul_assoc, product_change, map_sum,
      map_smul, LinearMap.trace_baseChange, smul_eq_mul] using h
  have zero (j : I) : c j = 0 := by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hd j)
    calc
      c j = ∑ i, c i * algebraMap K L (LinearMap.trace K V (e i * d j)) := by
        simp [dual, apply_ite]
      _ = ∑ i, ∑ k, algebraMap K L (a k) *
          (c i * algebraMap K L (LinearMap.trace K V (e i * e k))) := by
        rw [← ha]
        simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul, map_mul]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = 0 := by rw [Finset.sum_comm]; simp only [← Finset.mul_sum, vanish, mul_zero, Finset.sum_const_zero]
  simp [zero]

end Q473.TraceExtend17641
#print axioms Q473.TraceExtend17641.trace_extend
