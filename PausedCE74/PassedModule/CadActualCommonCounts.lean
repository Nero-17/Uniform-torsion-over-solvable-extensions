import CadCommonOpenImages

namespace Q473Plus.Cad

theorem actualCommonCounts {K L Γ X : Type} [Field K] [Field L] [Algebra K L]
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    (E : X → IntermediateField K L) [∀ x, FiniteDimensional K (E x)]
    (τ : ∀ x, (L ≃ₐ[E x] L) →* Γ) (d : ℕ) (Y : Set X)
    (U : Subgroup Γ) (ho : IsOpen (U : Set Γ))
    (common : ∀ x ∈ Y, Module.finrank K (E x) ≤ d → U ≤ (τ x).range) :
    ((fun x => (τ x).range) '' {x | x ∈ Y ∧ Module.finrank K (E x) ≤ d}).Finite ∧
    ∀ e ≤ d, ∀ T : Finset X, (∀ x ∈ T, x ∈ Y ∧ Module.finrank K (E x) ≤ e) →
      (∀ x ∈ T, Finite (Γ ⧸ (τ x).range)) ∧
      (∑ x ∈ T, Module.finrank K (E x) * Nat.card (Γ ⧸ (τ x).range)) ≤
        T.card * e * U.index := by
  obtain ⟨fin, bound⟩ := actualImagesOfCommonOpen34 U ho (fun x => (τ x).range)
    {x | x ∈ Y ∧ Module.finrank K (E x) ≤ d} (fun x hx => common x hx.1 hx.2)
  refine ⟨fin, ?_⟩
  intro e he T hT
  have count (x) (hx : x ∈ T) :=
    bound x ⟨(hT x hx).1, (hT x hx).2.trans he⟩
  refine ⟨fun x hx => (count x hx).1, ?_⟩
  calc
    _ ≤ ∑ _x ∈ T, e * U.index :=
      Finset.sum_le_sum fun x hx => Nat.mul_le_mul (hT x hx).2 (count x hx).2
    _ = T.card * e * U.index := by simp [Nat.mul_assoc]

end Q473Plus.Cad
