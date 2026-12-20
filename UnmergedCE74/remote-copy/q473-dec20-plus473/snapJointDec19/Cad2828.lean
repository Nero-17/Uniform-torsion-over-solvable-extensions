import TowerCad20Chart

namespace Q473Plus.Cad
open MvPolynomial

variable {k F ι : Type} [Field k] [Field F] [Algebra k F]

theorem chart_adjoin_eq_all_ratios (k : Type) [Field k] [Algebra k F]
    (x : ι → F) (i : ι) (hi : x i ≠ 0) :
    IntermediateField.adjoin k (Set.range fun j => x j / x i) =
      IntermediateField.adjoin k (Set.range fun p : ι × ι => x p.1 / x p.2) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j, rfl⟩
    exact IntermediateField.subset_adjoin k _ ⟨(j, i), rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨j, l⟩, rfl⟩
    let K := IntermediateField.adjoin k (Set.range fun a => x a / x i)
    have h (a : ι) : x a / x i ∈ K :=
      IntermediateField.subset_adjoin k _ ⟨a, rfl⟩
    change x j / x l ∈ K
    simpa only [div_div_div_cancel_right₀ hi] using K.div_mem (h j) (h l)

theorem chart_same_degree_ratio (x : ι → F) (i : ι) (hi : x i ≠ 0)
    (P Q : MvPolynomial ι k) {n : ℕ}
    (hp : P.IsHomogeneous n) (hq : Q.IsHomogeneous n) :
    aeval x P / aeval x Q ∈
      IntermediateField.adjoin k (Set.range fun j => x j / x i) := by
  let K := IntermediateField.adjoin k (Set.range fun j => x j / x i)
  have h (a : ι) : x a / x i ∈ K :=
    IntermediateField.subset_adjoin k _ ⟨a, rfl⟩
  simpa only [div_div_div_cancel_right₀ (pow_ne_zero n hi)] using
    K.div_mem (homogeneous_ratio_mem K x i h P hp)
      (homogeneous_ratio_mem K x i h Q hq)

end Q473Plus.Cad
