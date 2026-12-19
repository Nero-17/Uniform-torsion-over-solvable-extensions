import Q473.Polar.Assembly
import Q473.PolarBridge.Unpolarized
import Q473.Height.Counting

namespace Q473.PolarBridge

open Q473.Polar

/-- Apply the short-span criterion on the polarized ambient rings and then
pass to the direct factors. No choice of a putative gap enters the input. -/
theorem finite_family_rings {ι : Type*}
    (R S A Y : ι → Type*) [∀ i, Ring (R i)] [∀ i, Ring (S i)] [∀ i, NormedRing (A i)]
    [∀ i, Algebra ℚ (A i)] [∀ i, FiniteDimensional ℚ (A i)] [∀ i, Finite (Y i)]
    [∀ i, Nontrivial (A i)]
    (f : ∀ i, S i →+* A i) (hinj : ∀ i, Function.Injective (f i))
    (pair : ∀ i, A i →ₗ[ℚ] A i →ₗ[ℚ] ℚ)
    (hint : ∀ i (x y : S i), ∃ z : ℤ, pair i (f i x) (f i y) = (z : ℚ))
    (hsym : ∀ i (x y : A i), pair i x y = pair i y x)
    (hnorm : ∀ i (x : A i), (pair i x x : ℝ) = ‖x‖ ^ 2)
    (hspan : ∀ i, Submodule.span ℚ ((f i).toAddMonoidHom.range : Set (A i)) = ⊤)
    (C cap : ℕ) (U : ℝ) (hU : 0 ≤ U) (hone : ∀ i, ‖(1 : A i)‖ ≤ U)
    (hcard : ∀ i, Nat.card (Y i) ≤ C)
    (hcap : ∀ i, Module.finrank ℚ (A i) ≤ cap)
    (construct : ∀ (P : ℕ), 1 ≤ P → ∀ i k (r : ℝ), 1 ≤ k →
      k < Module.finrank ℚ (A i) →
      Module.finrank ℚ (shortSpan (f i).toAddMonoidHom.range r) = k →
      (1 : A i) ∈ shortSpan (f i).toAddMonoidHom.range r →
      Nonempty (MarkedIntersections (Y i) (f i).toAddMonoidHom.range k P r))
    (split : ∀ i, ZarhinFactor (R i) (S i))
    (rightIdeals : ∀ j, ∃ t : Set (S j), t.Finite ∧
      ∀ a : S j, a * a = a → ∃ b ∈ t, b * b = b ∧ Nonempty (RightIdealIso a b)) :
    ∃ s : Set ι, s.Finite ∧ ∀ i, ∃ j ∈ s, Nonempty (R i ≃+* R j) :=
  finite_unpolarized_rings R S split
    (finite_trace_rings S A Y f hinj pair hint hsym hnorm hspan
      C cap U hU hone hcard hcap construct) rightIdeals

/-- A bound on injective finite tuples gives both finiteness and a
cardinality bound, including when the point set is empty. -/
theorem finite_card_of_point_bound {X : Type*} {C : ℕ}
    (h : Q473.Height.PointBound X C) : Finite X ∧ Nat.card X ≤ C := by
  classical
  have hfin : Finite X := by
    by_contra hn
    letI : Infinite X := ⟨hn⟩
    let e := Infinite.natEmbedding X
    exact (Nat.not_succ_le_self C)
      (h (C + 1) (fun k => e k.val) (fun _ _ he => Fin.ext (e.injective he)))
  letI := Fintype.ofFinite X
  refine ⟨hfin, ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact h _ (Fintype.equivFin X).symm (Fintype.equivFin X).symm.injective

/-- The marking field Lᵢ can vary with the member of the family.
For an extension of degree at most m over a base field of degree at most d,
only the point bound at absolute degree d * m is used. -/
theorem finite_family_rings_of_bounded_extensions {ι : Type*}
    (R S A Y : ι → Type*) [∀ i, Ring (R i)] [∀ i, Ring (S i)] [∀ i, NormedRing (A i)]
    [∀ i, Algebra ℚ (A i)] [∀ i, FiniteDimensional ℚ (A i)] [∀ i, Nontrivial (A i)]
    (K L : ι → Type*) [∀ i, Field (K i)] [∀ i, Field (L i)]
    [∀ i, Algebra ℚ (K i)] [∀ i, Algebra ℚ (L i)] [∀ i, Algebra (K i) (L i)]
    [∀ i, IsScalarTower ℚ (K i) (L i)]
    [∀ i, FiniteDimensional ℚ (K i)] [∀ i, FiniteDimensional (K i) (L i)]
    (d m : ℕ) (hbase : ∀ i, Module.finrank ℚ (K i) ≤ d)
    (hext : ∀ i, Module.finrank (K i) (L i) ≤ m)
    (points : ∃ C : ℕ, ∀ i, Module.finrank ℚ (L i) ≤ d * m →
      Q473.Height.PointBound (Y i) C)
    (f : ∀ i, S i →+* A i) (hinj : ∀ i, Function.Injective (f i))
    (pair : ∀ i, A i →ₗ[ℚ] A i →ₗ[ℚ] ℚ)
    (hint : ∀ i (x y : S i), ∃ z : ℤ, pair i (f i x) (f i y) = (z : ℚ))
    (hsym : ∀ i (x y : A i), pair i x y = pair i y x)
    (hnorm : ∀ i (x : A i), (pair i x x : ℝ) = ‖x‖ ^ 2)
    (hspan : ∀ i, Submodule.span ℚ ((f i).toAddMonoidHom.range : Set (A i)) = ⊤)
    (cap : ℕ) (U : ℝ) (hU : 0 ≤ U) (hone : ∀ i, ‖(1 : A i)‖ ≤ U)
    (hcap : ∀ i, Module.finrank ℚ (A i) ≤ cap)
    (construct : ∀ (P : ℕ), 1 ≤ P → ∀ i k (r : ℝ), 1 ≤ k →
      k < Module.finrank ℚ (A i) →
      Module.finrank ℚ (shortSpan (f i).toAddMonoidHom.range r) = k →
      (1 : A i) ∈ shortSpan (f i).toAddMonoidHom.range r →
      Nonempty (MarkedIntersections (Y i) (f i).toAddMonoidHom.range k P r))
    (split : ∀ i, ZarhinFactor (R i) (S i))
    (rightIdeals : ∀ j, ∃ t : Set (S j), t.Finite ∧
      ∀ a : S j, a * a = a → ∃ b ∈ t, b * b = b ∧ Nonempty (RightIdealIso a b)) :
    ∃ s : Set ι, s.Finite ∧ ∀ i, ∃ j ∈ s, Nonempty (R i ≃+* R j) := by
  obtain ⟨C, hC⟩ := points
  have hdegree (i : ι) : Module.finrank ℚ (L i) ≤ d * m := by
    rw [← Module.finrank_mul_finrank ℚ (K i) (L i)]
    exact Nat.mul_le_mul (hbase i) (hext i)
  have counts (i : ι) := finite_card_of_point_bound (hC i (hdegree i))
  letI : ∀ i, Finite (Y i) := fun i => (counts i).1
  exact finite_family_rings R S A Y f hinj pair hint hsym hnorm hspan
    C cap U hU hone (fun i => (counts i).2) hcap construct split rightIdeals

end Q473.PolarBridge
