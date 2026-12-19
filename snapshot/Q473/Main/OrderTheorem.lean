import Q473.Main.ProjectiveGeometry
import Q473.PolarBridge.CornerSemisimple
import Q473.DepthBridge.ProductJZ
import Q473.ModelBridge.DualRepresentatives
import Q473.DepthBridge.FixedRational

namespace Q473.Main
open Q473.Variety Q473.PolarBridge Q473.ModelBridge Q473.DepthBridge

/-- Jordan–Zassenhaus for right lattices of a fixed integral rank over a
full order in a finite-dimensional semisimple rational algebra. -/
def OrderLatticeFiniteness : Prop :=
  ∀ (R A : Type) [Ring R] [Ring A] [Algebra ℚ A] [Module.Free ℤ R] [Module.Finite ℤ R]
    [FiniteDimensional ℚ A] [IsSemisimpleRing A] (f : R →+* A), Function.Injective f →
    (∀ x : A, ∃ n : ℕ, 0 < n ∧ ∃ r : R, f r = n • x) →
    ∀ n : ℕ, JordanZassenhaus.{0} Rᵐᵒᵖ (Fin n)

private theorem trivial_jz (R : Type) [Ring R] [Subsingleton R] (n : ℕ) :
    JordanZassenhaus.{0} R (Fin n) := by
  intro I V _ basis a
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨∅, Set.finite_empty, fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨j⟩ := h
    refine ⟨{j}, Set.finite_singleton _, fun i => ⟨j, Set.mem_singleton _,
      (Classical.choice (basis i)).trans (Classical.choice (basis j)).symm, ?_⟩⟩
    intro r x
    rw [Subsingleton.elim r 0, map_zero, map_zero, LinearMap.zero_apply,
      LinearMap.zero_apply, map_zero]

/-- For the Coleman implication the only polarisation data needed are
the ambient product and its positive Betti comparison. -/
def PolarisedComparisons : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (X : AbelianVariety K),
    0 < X.dim → Nonempty (PolarizedSources X)

theorem polarisedComparisons_of_level (level : SymplecticUniformisation) :
    PolarisedComparisons := by
  intro K _ _ X hp
  obtain ⟨Z, _⟩ := level X.dim hp
  exact ⟨Z K X rfl⟩

theorem fixed_order_lattices_of_comparison (actions : IntegralProductActions)
    (level : PolarisedComparisons) (lattices : OrderLatticeFiniteness)
    {K : Type} [Field K] [NumberField K] (X : AbelianVariety K)
    (F : IntermediateField K (AlgebraicClosure K)) (n : ℕ) :
    JordanZassenhaus.{0} (↥(fixedEndRing X F))ᵐᵒᵖ (Fin n) := by
  rcases Nat.eq_zero_or_pos X.dim with hz | hp
  · obtain ⟨ρ, hρ⟩ := actions X
    have eq (a b : ↥(geometricEndRing X)) : a = b := by
      apply hρ
      apply LinearMap.ext
      intro x
      funext j
      have := j.isLt
      simp [hz] at this
    let : Subsingleton ↥(fixedEndRing X F) :=
      ⟨fun a b => Subtype.ext (congrArg (fun r : ↥(geometricEndRing X) => r.val)
        (eq ⟨a.val, a.property.1⟩ ⟨b.val, b.property.1⟩))⟩
    exact trivial_jz _ _
  obtain ⟨P⟩ := level X hp
  let := P.starF F
  obtain ⟨A, ring, alg, f, inj, den, fd, free, finite⟩ := fixedRational actions X F
  let : IsSemisimpleRing A :=
    semisimple_of_zarhin (P.bettiF F) (P.product.actualSplit F).split f inj den
  exact lattices _ A f inj den n

theorem all_order_lattices_of_comparison (comparison : ComplexComparisonAll)
    (level : PolarisedComparisons)
    (lattices : OrderLatticeFiniteness) (g d : ℕ) :
    OppositeOrderJZ ∧ ProductJordanZassenhaus ∧
    ∀ j : Member g d, JordanZassenhaus.{1} (MemberOrder j) (Fin (2*g)) := by
  have c : IntegralComparison := comparison.integral
  have opposite : OppositeOrderJZ := fun K _ _ X F _ n _ => fixed_order_lattices_of_comparison c.actions level lattices X F n
  refine ⟨opposite, productJordanZassenhaus_of_opposite opposite, fun i => ?_⟩
  obtain ⟨F, _, _, _, _, eq, _⟩ := member_end_field_bound i (chosenHomology comparison i)
    (chosenTorus comparison i).faithful (chosenTorus comparison i).rank
  have hj := fixed_order_lattices_of_comparison c.actions level lattices i.variety F (2*g)
  rw [eq] at hj
  exact jordanZassenhaus_of_opposite hj

theorem fixed_order_lattices (actions : IntegralProductActions)
    (level : SymplecticUniformisation) (lattices : OrderLatticeFiniteness)
    {K : Type} [Field K] [NumberField K] (X : AbelianVariety K)
    (F : IntermediateField K (AlgebraicClosure K)) (n : ℕ) :
    JordanZassenhaus.{0} (↥(fixedEndRing X F))ᵐᵒᵖ (Fin n) :=
  fixed_order_lattices_of_comparison actions (polarisedComparisons_of_level level) lattices X F n

theorem all_order_lattices (comparison : ComplexComparisonAll) (level : SymplecticUniformisation)
    (lattices : OrderLatticeFiniteness) (g d : ℕ) :
    OppositeOrderJZ ∧ ProductJordanZassenhaus ∧
    ∀ j : Member g d, JordanZassenhaus.{1} (MemberOrder j) (Fin (2*g)) :=
  all_order_lattices_of_comparison comparison (polarisedComparisons_of_level level) lattices g d

end Q473.Main
