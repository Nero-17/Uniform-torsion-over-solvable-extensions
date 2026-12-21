import Mathlib

open MeasureTheory
namespace Q473Plus.Cad

theorem volume_finite_projection_uniform
    {G X D : Type*} [Group G] [MulAction G X] [MulAction G D]
    [MulAction.IsPretransitive G D] [Fintype D] [Nonempty D]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (inv : ∀ (g : G) (A : Set X), MeasurableSet A →
      μ ((fun x : X => g • x) ⁻¹' A) = μ A)
    (p : X → D) (eqv : ∀ (g : G) x, p (g • x) = g • p x)
    (meas : ∀ d, MeasurableSet {x | p x = d}) :
    ∀ s : Finset D, MeasurableSet {x | p x ∈ s} ∧
      (μ {x | p x ∈ s}).toReal = (s.card : ℝ) / Fintype.card D := by
  classical
  let a : D := Classical.choice (inferInstance : Nonempty D)
  let c := (μ {x | p x = a}).toReal
  have equal (d : D) : (μ {x | p x = d}).toReal = c := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G d a
    have pre : (fun x : X => g • x) ⁻¹' {x | p x = a} = {x | p x = d} := by
      ext x
      change p (g • x) = a ↔ p x = d
      rw [eqv, ← hg]
      exact (MulAction.injective g).eq_iff
    rw [← pre, inv g _ (meas a)]
  have count (s : Finset D) : MeasurableSet {x | p x ∈ s} ∧
      (μ {x | p x ∈ s}).toReal = (s.card : ℝ) * c := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert d s hd ih =>
      have split : {x | p x ∈ insert d s} = {x | p x = d} ∪ {x | p x ∈ s} := by
        ext x
        simp
      have dis : Disjoint {x | p x = d} {x | p x ∈ s} := by
        apply Set.disjoint_left.mpr
        intro x hx hs
        exact hd ((show p x = d from hx) ▸ (show p x ∈ s from hs))
      rw [split]
      refine ⟨(meas d).union ih.1, ?_⟩
      rw [measure_union dis ih.1, ENNReal.toReal_add (measure_ne_top μ _)
        (measure_ne_top μ _), equal, ih.2, Finset.card_insert_of_notMem hd]
      push_cast
      ring
  have total : 1 = (Fintype.card D : ℝ) * c := by
    simpa using (count Finset.univ).2
  intro s
  refine ⟨(count s).1, ?_⟩
  rw [(count s).2]
  apply (eq_div_iff (by positivity : (Fintype.card D : ℝ) ≠ 0)).mpr
  calc
    _ = (s.card : ℝ) * ((Fintype.card D : ℝ) * c) := by ring
    _ = _ := by rw [← total, mul_one]

end Q473Plus.Cad
