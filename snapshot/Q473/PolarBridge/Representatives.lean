import Q473.PolarBridge.Presentation
import Q473.PolarBridge.Homology
import Q473.ModelBridge.MemberField

namespace Q473.PolarBridge

open Q473.Main Q473.ModelBridge Q473.PrimeBridge Q473.Rank
open Q473.CountBridge AlgebraicGeometry CategoryTheory

noncomputable section
variable {k : Type} [Field k] [CharZero k] [Algebra ℚ k] [FiniteDimensional ℚ k]
    {Y : Scheme.{0}} {N u g d : ℕ}
    {admissible : Problem k → Prop} {target : ∀ T Z : Scheme.{0}, (Z ⟶ T) → Prop}

/-- One point-count bound suffices for the ground field and for the fields
where all the geometric endomorphisms are rational. -/
def endDegree (g d : ℕ) := d * 3 ^ ((2 * g) ^ 4)

abbrev memberBaseOrder (i : Member g d) := ↥(fixedEndRing i.variety ⊥)

/-- Input to the moduli argument over the indicated finite intermediate
fields. The order here is the subring of geometric maps fixed by Galois. -/
abbrev Presentations (y : Y ⟶ ptSpec k) (N u g d : ℕ) :=
  ∀ (i : Member g d) (F : IntermediateField i.K (AlgebraicClosure i.K)),
    FiniteDimensional i.K F → Module.finrank ℚ F ≤ endDegree g d →
      Presentation y N u ↥F ↥(fixedEndRing i.variety F)

variable (y : Y ⟶ ptSpec k)
    (models : HasEligibleWeilModels y (endDegree g d * levelBound N u) admissible)
    (geometry : HasStratifications admissible target) (lang : LangFor target)
    (D : Presentations y N u g d)

include models geometry lang D in
theorem finite_fixed_orders
    (F : ∀ i : Member g d, IntermediateField i.K (AlgebraicClosure i.K))
    (hF : ∀ i : Member g d, FiniteDimensional i.K (F i))
    (hb : ∀ i, Module.finrank ℚ (F i) ≤ endDegree g d) :
    ∃ s : Set (Member g d), s.Finite ∧ ∀ i, ∃ j ∈ s,
      Nonempty (↥(fixedEndRing i.variety (F i)) ≃+* ↥(fixedEndRing j.variety (F j))) := by
  letI : ∀ i : Member g d, FiniteDimensional i.K (F i) := hF
  letI : ∀ i, FiniteDimensional ℚ (F i) := fun i => Module.Finite.trans i.K (F i)
  exact finite_representatives_of_geometry y models geometry lang
    (fun i => ↥(F i)) (fun i => ↥(fixedEndRing i.variety (F i))) hb
    (fun i => D i (F i) (hF i) (hb i))

include models geometry lang D in
theorem finite_base_orders :
    ∃ s : Set (Member g d), s.Finite ∧ ∀ i : Member g d, ∃ j ∈ s,
      Nonempty (memberBaseOrder i ≃+* memberBaseOrder j) := by
  refine finite_fixed_orders y models geometry lang D (fun _ => ⊥)
    (fun _ => inferInstance) ?_
  intro i
  rw [← Module.finrank_mul_finrank ℚ i.K
    (↥(⊥ : IntermediateField i.K (AlgebraicClosure i.K))), IntermediateField.finrank_bot,
    mul_one]
  unfold endDegree
  exact i.degree.trans (Nat.le_mul_of_pos_right _ (by positivity))

variable {H : Member g d → Type} [∀ i, AddCommGroup (H i)]
    [∀ i, Module.Free ℤ (H i)] [∀ i, Module.Finite ℤ (H i)]
    (ρ : ∀ i : Member g d, MemberOrder i →+* Module.End ℤ (H i))
    (faithful : ∀ i, Function.Injective (ρ i))
    (rank : ∀ i, Module.finrank ℤ (H i) = 2 * g)

include models geometry lang D ρ faithful rank in
theorem finite_geometric_orders :
    ∃ s : Set (Member g d), s.Finite ∧ ∀ i : Member g d, ∃ j ∈ s,
      Nonempty (MemberOrder i ≃+* MemberOrder j) := by
  choose F hF hGal hrel hb heq hmaps using fun i : Member g d =>
    member_end_field_bound i (ρ i) (faithful i) (rank i)
  obtain ⟨s, hs, cover⟩ := finite_fixed_orders y models geometry lang D F hF hb
  refine ⟨s, hs, fun i => ?_⟩
  obtain ⟨j, hj, e⟩ := cover i
  rw [heq i, heq j] at e
  exact ⟨j, hj, e⟩

include models geometry lang D ρ faithful rank in
theorem homology_models_of_geometry
    (jz : ∀ j : Member g d, JordanZassenhaus.{1} (MemberOrder j) (Fin (2 * g)))
    (decomp : ∀ i : Member g d, SplitHomology i.variety
      (fun a : MemberOrder i => matrixAction (ρ i) (homologyCoordinates (rank i)) a)) :
    letI : ∀ i : Member g d, Module.Free ℤ (MemberOrder i) :=
      fun i => (endomorphismOrder_free_finite (ρ i) (faithful i)).1
    letI : ∀ i : Member g d, Module.Finite ℤ (MemberOrder i) :=
      fun i => (endomorphismOrder_free_finite (ρ i) (faithful i)).2
    let h := fun i => homologyCoordinates (rank i)
    ∃ (T : Type) (_ : Fintype T) (j : T → Member g d),
      (∀ i, ∃ t, Realises ρ h i (j t)) ∧
      ∀ t (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
        (x : Fin (Module.finrank ℤ (MemberOrder (j t))) → K),
        HasRepeatedBlocks (linComb (basisMatrices ρ h (j t)) x) := by
  obtain ⟨s, hs, cover⟩ := finite_geometric_orders y models geometry lang D ρ faithful rank
  exact finite_member_homology_models ρ faithful rank s hs cover (fun j _ => jz j) decomp

end
end Q473.PolarBridge
