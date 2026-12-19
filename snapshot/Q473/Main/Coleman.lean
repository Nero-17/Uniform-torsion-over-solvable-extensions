import Q473.Main.AllDimensions

noncomputable section
namespace Q473.Main
open AlgebraicGeometry CategoryTheory
open Q473.Variety Q473.Division Q473.PolarBridge Q473.ModelBridge
open Q473.DepthBridge Q473.PrimeBridge Q473.CountBridge Q473.Height

/-- The same level problem is used before and after a finite extension. -/
def FixedModuliFor (target : ∀ (T Z : Scheme.{0}), (Z ⟶ T) → Prop) : Prop :=
  ∀ n D : ℕ, 0 < n →
    ∃ (k : Type) (_ : Field k) (_ : NumberField k)
      (Y : Scheme.{0}) (y : Y ⟶ ptSpec k)
      (u : ℕ) (good : VarietyProperty.{0}),
      HasControlledWeilModels y (D * levelBound (16 * n) u) good ∧
      GeometricSplitting k ∧ FiberPowerInput k good target ∧
      ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K), A.dim = n →
        ∀ (F : IntermediateField K (AlgebraicClosure K)),
          FiniteDimensional K F → Module.finrank ℚ F ≤ D →
          Nonempty (Presentation y (16*n) u ↥F ↥(fixedEndRing A F))

abbrev FixedModuli := FixedModuliFor schemeHeightTarget

abbrev FixedDimension (n d : ℕ) :=
  {i : ProductEntry n d // i.variety.dim = n}

theorem coleman_fixed
    {target : ∀ (T Z : Scheme.{0}), (Z ⟶ T) → Prop} (lang : LangFor target)
    (moduli : FixedModuliFor target) {n D : ℕ} (hn : 0 < n)
    {J : Type 1} (K : J → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (A : ∀ i, AbelianVariety (K i)) (dim : ∀ i, (A i).dim = n)
    (F : ∀ i, IntermediateField (K i) (AlgebraicClosure (K i)))
    (fin : ∀ i, FiniteDimensional (K i) (F i)) (deg : ∀ i, Module.finrank ℚ (F i) ≤ D) :
    ∃ s : Set J, s.Finite ∧ ∀ i, ∃ j ∈ s,
      Nonempty (↥(fixedEndRing (A i) (F i)) ≃+* ↥(fixedEndRing (A j) (F j))) := by
  obtain ⟨k, hk, hnf, Y, y, u, good, models, split, powers, data⟩ := moduli n D hn
  let : Field k := hk
  let : NumberField k := hnf
  letI : ∀ i, FiniteDimensional (K i) (F i) := fin
  letI : ∀ i, FiniteDimensional ℚ (F i) := fun i => Module.Finite.trans (K i) (F i)
  exact finite_representatives_of_geometry (d := D) (N := 16*n) (u := u)
    y models.eligible (split.stratifications powers) lang
    (fun i => ↥(F i)) (fun i => ↥(fixedEndRing (A i) (F i))) deg
    (fun i => Classical.choice (data (K i) (A i) (dim i) (F i) (fin i) (deg i)))

theorem coleman_base_all
    {target : ∀ (T Z : Scheme.{0}), (Z ⟶ T) → Prop} (lang : LangFor target)
    (moduli : FixedModuliFor target) (actions : IntegralProductActions) : ProductColeman := by
  apply productColeman_of_dimensions
  intro a d n _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · apply finite_zero_orders
    intro i
    obtain ⟨f, hf⟩ := actions i.val.variety
    exact subsingleton_zero_order i.val i.property f hf
  let J := {i : ProductEntry a d // i.variety.dim = n}
  refine coleman_fixed lang moduli (D := d) hn (fun i : J => i.val.K)
    (fun i => i.val.variety) (fun i => i.property) (fun _ => ⊥)
    (fun _ => inferInstance) ?_
  intro i
  rw [← Module.finrank_mul_finrank ℚ i.val.K
    (↥(⊥ : IntermediateField i.val.K (AlgebraicClosure i.val.K))),
    IntermediateField.finrank_bot, mul_one]
  exact i.val.degree

/-- No restriction on geometric simple factors occurs in this assertion. -/
theorem coleman_geometric_all
    {target : ∀ (T Z : Scheme.{0}), (Z ⟶ T) → Prop} (lang : LangFor target)
    (moduli : FixedModuliFor target) (actions : IntegralProductActions)
    {n d : ℕ} (hn : 0 < n) :
    ∃ s : Set (FixedDimension n d), s.Finite ∧ ∀ i : FixedDimension n d, ∃ j ∈ s,
      Nonempty (↥(geometricEndRing i.val.variety) ≃+* ↥(geometricEndRing j.val.variety)) := by
  have fieldOfDefinition (i : FixedDimension n d) :
      ∃ F : IntermediateField i.val.K (AlgebraicClosure i.val.K),
        FiniteDimensional i.val.K F ∧ Module.finrank ℚ F ≤ endDegree n d ∧
        fixedEndRing i.val.variety F = geometricEndRing i.val.variety := by
    obtain ⟨f, hf⟩ := actions i.val.variety
    obtain ⟨F, hfin, _, hdeg, hfix⟩ :=
      geometric_end_field_bound i.val.variety f hf (by simp)
    refine ⟨F, hfin, ?_, ?_⟩
    · rw [← Module.finrank_mul_finrank ℚ i.val.K F]
      rw [i.property] at hdeg
      exact Nat.mul_le_mul i.val.degree hdeg
    · apply SetLike.ext
      intro r
      exact ⟨fun h => h.1, fun h => ⟨h, fun σ hσ => hfix σ hσ ⟨r, h⟩⟩⟩
  choose F hfin hdeg hgeom using fieldOfDefinition
  obtain ⟨s, hs, cover⟩ := coleman_fixed lang moduli hn
    (fun i : FixedDimension n d => i.val.K) (fun i => i.val.variety)
    (fun i => i.property) F hfin hdeg
  refine ⟨s, hs, fun i => ?_⟩
  obtain ⟨j, hj, he⟩ := cover i
  rw [hgeom i, hgeom j] at he
  exact ⟨j, hj, he⟩

end Q473.Main
