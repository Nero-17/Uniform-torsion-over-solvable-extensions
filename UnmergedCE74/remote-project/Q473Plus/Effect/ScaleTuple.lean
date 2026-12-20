import Q473Plus.Effect.ChartTuple

namespace Q473Plus.Effect.Payload
variable {K S J : Type} [Field K] [Field S] [Algebra K S]
    (A : J → Subalgebra K S) (h t : J → Sˣ) (u : Sˣ)

private theorem scaledFactor (d : ℤ × ℤ) (j : J) (s : S) :
    s * (u : S)^d.1 * chartFactor (fun i => h i / u) t d j =
      s * chartFactor h t d j := by
  rw [mul_assoc, ← Units.val_zpow_eq_zpow_val]
  unfold chartFactor
  rw [← Units.val_mul, div_zpow, ← mul_assoc (u ^ d.1),
    mul_comm (u ^ d.1), div_mul_cancel]

theorem scaleTuple (d : ℤ × ℤ) (s : S × (∀ j, A j))
    (hs : s ∈ tupleSpace A h t d) :
    (s.1 * (u : S)^d.1,s.2) ∈ tupleSpace A (fun j => h j / u) t d := by
  obtain ⟨w,rfl⟩ := hs
  have mem : w.val * (u : S)^d.1 ∈ chartSpace A (fun j => h j / u) t d := by
    intro j
    rw [scaledFactor]
    exact w.property j
  refine ⟨⟨_,mem⟩, Prod.ext rfl ?_⟩
  funext j
  exact Subtype.ext (scaledFactor h t u d j w.val)

theorem unscaleTuple (d : ℤ × ℤ) (s : S × (∀ j, A j))
    (hs : s ∈ tupleSpace A (fun j => h j / u) t d) :
    (s.1 / (u : S)^d.1,s.2) ∈ tupleSpace A h t d := by
  obtain ⟨w,rfl⟩ := hs
  have eq (j : J) : w.val / (u : S)^d.1 * chartFactor h t d j =
      w.val * chartFactor (fun i => h i / u) t d j := by
    rw [← scaledFactor h t u d j (w.val / (u : S)^d.1),
      div_mul_cancel₀ _ (zpow_ne_zero _ u.ne_zero)]
  have mem : w.val / (u : S)^d.1 ∈ chartSpace A h t d := by
    intro j
    rw [eq j]
    exact w.property j
  refine ⟨⟨_,mem⟩, Prod.ext rfl ?_⟩
  funext j
  exact Subtype.ext (eq j)

theorem scaleBig (big : ∃ a : ℕ, 0 < a ∧ ∃ s ∈ chartSpace A h t (-1,a), s ≠ 0) :
    ∃ a : ℕ, 0 < a ∧ ∃ s ∈ chartSpace A (fun j => h j / u) t (-1,a), s ≠ 0 := by
  obtain ⟨a,ha,s,hs,hn⟩ := big
  refine ⟨a,ha,s * (u : S)^(-1 : ℤ),?_,mul_ne_zero hn (zpow_ne_zero _ u.ne_zero)⟩
  intro j
  rw [scaledFactor h t u (-1,a) j s]
  exact hs j

end Q473Plus.Effect.Payload

