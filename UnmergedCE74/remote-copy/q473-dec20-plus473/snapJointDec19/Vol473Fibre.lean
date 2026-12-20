import Mathlib

namespace Q473Plus.Cad

theorem transverseFibre {L Y D : Type} [TopologicalSpace Y]
    [TopologicalSpace L] [DiscreteTopology L] (e : L → ℕ)
    (B : Set ℂ) (b : ℂ) (hb : b ∈ B) (π : Y → ℂ)
    (c : Y ≃ {p : L × ℂ // p.2 ^ e p.1 ∈ B})
    (hc : Continuous (fun y => (c y).val))
    (proj : ∀ y, (c y).val.2 ^ e (c y).val.1 = π y)
    (s : D ≃ {y : Y // π y = b}) (σ : Equiv.Perm D)
    (mon : ∀ a : D, ∃ g : ℝ → Y, ContinuousOn g (Set.Icc 0 1) ∧
      g 0 = (s a).val ∧ g 1 = (s (σ a)).val ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, π (g t) = Complex.exp (2 * Real.pi * Complex.I * t) * b) :
    ∃ chart : D ≃ {p : L × ℂ // p.2 ^ e p.1 = b},
      ∀ a : D, ∃ f : ℝ → ℂ, ContinuousOn f (Set.Icc 0 1) ∧
        f 0 = (chart a).val.2 ∧
        (chart (σ a)).val = ((chart a).val.1, f 1) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ^ e (chart a).val.1 =
          Complex.exp (2 * Real.pi * Complex.I * t) * b := by
  classical
  let restrict : {y : Y // π y = b} → {p : L × ℂ // p.2 ^ e p.1 = b} :=
    fun y => ⟨(c y.val).val, (proj y.val).trans y.property⟩
  have bij : Function.Bijective restrict := by
    constructor
    · intro x y h
      have hs := congrArg Subtype.val h
      exact Subtype.ext (c.injective (Subtype.ext hs))
    · intro p
      let q : {p : L × ℂ // p.2 ^ e p.1 ∈ B} := ⟨p.val, p.property.symm ▸ hb⟩
      have h : π (c.symm q) = b := by
        rw [← proj, c.apply_symm_apply]
        exact p.property
      refine ⟨⟨c.symm q, h⟩, Subtype.ext ?_⟩
      change (c (c.symm q)).val = p.val
      rw [c.apply_symm_apply]
  refine ⟨s.trans (Equiv.ofBijective restrict bij), ?_⟩
  intro a
  obtain ⟨g, hg, g0, g1, gp⟩ := mon a
  have hpath := hc.comp_continuousOn hg
  have stay (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (c (g t)).val.1 = (c (s a).val).val.1 := by
    let test : L → ℝ := fun l => if l = (c (s a).val).val.1 then 0 else 1
    have htest : Continuous test := continuous_of_discreteTopology
    have hcont : ContinuousOn (fun v => test (c (g v)).val.1) (Set.Icc 0 t) :=
      (htest.comp_continuousOn hpath.fst).mono (Set.Icc_subset_Icc_right ht.2)
    by_contra hn
    have hm : (1/2 : ℝ) ∈ Set.Icc (test (c (g 0)).val.1) (test (c (g t)).val.1) := by
      simp only [test, g0, ite_eq_left rfl, ite_eq_right hn, Set.mem_Icc]
      norm_num
    obtain ⟨v, _, hv⟩ := intermediate_value_Icc ht.1 hcont hm
    change test (c (g v)).val.1 = (1/2 : ℝ) at hv
    unfold test at hv
    split at hv <;> norm_num at hv
  refine ⟨fun t => (c (g t)).val.2, hpath.snd, ?_, ?_, ?_⟩
  · change (c (g 0)).val.2 = (c (s a).val).val.2
    rw [g0]
  · change (c (s (σ a)).val).val = ((c (s a).val).val.1, (c (g 1)).val.2)
    rw [← g1]
    exact Prod.ext (stay 1 ⟨zero_le_one, le_rfl⟩) rfl
  · intro t ht
    change (c (g t)).val.2 ^ e (c (s a).val).val.1 = _
    rw [← stay t ht, proj, gp t ht]

end Q473Plus.Cad
