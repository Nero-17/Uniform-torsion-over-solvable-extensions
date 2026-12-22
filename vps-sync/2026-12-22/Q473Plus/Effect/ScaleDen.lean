import Q473Plus.Effect.ChartSectionSpace

namespace Q473Plus.Effect.Payload

variable {K S J : Type} [Field K] [Field S] [Algebra K S]

def scaledDen (f : J → Sˣ) (δ : J → ℕ) (u : Sˣ) (j : J) : Sˣ :=
  f j * u ^ δ j

theorem scaleDen (A : J → Subalgebra K S) (h t : J → Sˣ)
    (f : J → Sˣ) (δ : J → ℕ)
    (ratios : ∀ j q, (f j : S) * (h q : S)^(δ j) ∈ A q)
    (unit : ∀ j, IsUnit (⟨_,ratios j j⟩ : A j))
    (overlap : ∀ j q, (t j : S) / (t q : S) ∈
      Algebra.adjoin K (insert (((f j : S) * (h q : S)^(δ j))⁻¹) (A q : Set S)))
    (u : Sˣ) :
    ∃ ratios' : ∀ j q, (scaledDen f δ u j : S) * ((h q / u : Sˣ) : S)^(δ j) ∈ A q,
      (∀ j, IsUnit (⟨_,ratios' j j⟩ : A j)) ∧
      ∀ j q, (t j : S) / (t q : S) ∈ Algebra.adjoin K
        (insert (((scaledDen f δ u j : S) * ((h q / u : Sˣ) : S)^(δ j))⁻¹) (A q : Set S)) := by
  have eq (j q : J) :
      (scaledDen f δ u j : S) * ((h q / u : Sˣ) : S)^(δ j) =
        (f j : S) * (h q : S)^(δ j) := by
    have e : scaledDen f δ u j * (h q / u) ^ δ j = f j * h q ^ δ j := by
      rw [scaledDen,mul_assoc,← mul_pow,mul_comm u,div_mul_cancel]
    have vp (a : Sˣ) (k : ℕ) : ((a ^ k : Sˣ) : S) = (a : S) ^ k := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, Units.val_mul, ih, pow_succ]
    simpa only [Units.val_mul,vp] using congrArg (fun a : Sˣ => (a : S)) e
  have ratios' (j q : J) :
      (scaledDen f δ u j : S) * ((h q / u : Sˣ) : S)^(δ j) ∈ A q := by
    rw [eq]
    exact ratios j q
  refine ⟨ratios',?_,?_⟩
  · intro j
    rw [show (⟨_,ratios' j j⟩ : A j) = (⟨_,ratios j j⟩ : A j) from Subtype.ext (eq j j)]
    exact unit j
  · intro j q
    rw [eq]
    exact overlap j q

end Q473Plus.Effect.Payload

