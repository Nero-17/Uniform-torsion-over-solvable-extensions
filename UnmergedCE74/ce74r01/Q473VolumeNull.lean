import Mathlib

open Filter Topology MeasureTheory
namespace Q473Plus.Cad

open scoped Classical in
theorem volume_null_of_separating_projections
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {D : ℕ → Type*} [∀ n, Fintype (D n)]
    (p : ∀ n, X → D n)
    (refines : ∀ n m, n ≤ m → ∀ x y, p m x = p m y → p n x = p n y)
    (separates : ∀ x y, (∀ n, p n x = p n y) → x = y)
    (clopenMeas : ∀ n (s : Finset (D n)), MeasurableSet {x | p n x ∈ s})
    (uniform : ∀ n (s : Finset (D n)),
      (μ {x | p n x ∈ s}).toReal = (s.card : ℝ) / Fintype.card (D n))
    (g : X → X) (σ : ∀ n, D n → D n)
    (equivariance : ∀ n x, p n (g x) = σ n (p n x))
    (null : μ {x | g x = x} = 0) :
    Tendsto (fun n =>
      ((Finset.univ.filter fun d : D n => σ n d = d).card : ℝ) /
        Fintype.card (D n)) atTop (𝓝 0) := by
  let F : ∀ n, Finset (D n) := fun n => Finset.univ.filter fun d => σ n d = d
  let E : ℕ → Set X := fun n => {x | p n x ∈ F n}
  have mem (n : ℕ) (x : X) : x ∈ E n ↔ p n (g x) = p n x := by
    simp [E, F, equivariance]
  have dec : Antitone E := by
    intro n m h x hx
    exact (mem n x).mpr (refines n m h _ _ ((mem m x).mp hx))
  have inter : (⋂ n, E n) = {x | g x = x} := by
    ext x
    rw [Set.mem_iInter]
    exact ⟨fun h => separates _ _ (fun n => (mem n x).mp (h n)),
      fun h n => (mem n x).mpr (congrArg (p n) (show g x = x from h))⟩
  have conv := tendsto_measure_iInter_atTop
    (μ := μ) (fun n => (clopenMeas n (F n)).nullMeasurableSet)
    dec ⟨0, measure_ne_top μ (E 0)⟩
  rw [inter, null] at conv
  have realConv := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp conv
  simp only [Function.comp_def, ENNReal.toReal_zero] at realConv
  exact realConv.congr (Eventually.of_forall fun n => uniform n (F n))

end Q473Plus.Cad
