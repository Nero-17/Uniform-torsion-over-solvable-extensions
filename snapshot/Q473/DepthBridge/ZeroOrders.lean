import Q473.DepthBridge.ProductEntry
import Q473.DepthBridge.ActualFamily
import Q473.PolarBridge.Presentation

namespace Q473.DepthBridge

open Q473.ModelBridge Q473.Variety

theorem subsingleton_zero_order {a D : ℕ} (i : ProductEntry a D)
    (hi : i.variety.dim = 0)
    (ρ : ↥(geometricEndRing i.variety) →+* Module.End ℤ (Fin (2 * i.variety.dim) → ℤ))
    (hf : Function.Injective ρ) : Subsingleton (productOrder i) := by
  have heq (f g : ↥(geometricEndRing i.variety)) : f = g := by
    apply hf
    apply LinearMap.ext
    intro x
    funext j
    have hpos : 0 < 2 * i.variety.dim := (Nat.zero_le j.val).trans_lt j.isLt
    simp [hi] at hpos
  constructor
  intro f g
  exact Subtype.ext (congrArg (fun x : ↥(geometricEndRing i.variety) => x.val)
    (heq ⟨f.val, f.property.1⟩ ⟨g.val, g.property.1⟩))

theorem finite_zero_orders (a D : ℕ)
    (h : ∀ i : {i : ProductEntry a D // i.variety.dim = 0}, Subsingleton (productOrder i.val)) :
    ∃ s : Set {i : ProductEntry a D // i.variety.dim = 0}, s.Finite ∧
      ∀ i : {i : ProductEntry a D // i.variety.dim = 0}, ∃ j ∈ s,
        Nonempty (productOrder i.val ≃+* productOrder j.val) := by
  by_cases hne : Nonempty {i : ProductEntry a D // i.variety.dim = 0}
  · obtain ⟨j⟩ := hne
    refine ⟨{j}, Set.finite_singleton j, fun i => ⟨j, Set.mem_singleton j, ⟨?_⟩⟩⟩
    haveI := h i
    haveI := h j
    exact {
      toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _
      map_add' := fun _ _ => Subsingleton.elim _ _
    }
  · exact ⟨∅, Set.finite_empty, fun i => False.elim (hne ⟨i⟩)⟩

open Q473.Polar Q473.PolarBridge Q473.CountBridge AlgebraicGeometry CategoryTheory

/-- A common moduli problem in each positive dimension for the ambient
Zarhin products. The extension-degree allowance includes the level field. -/
def ProductPresentations : Prop :=
  ∀ a D n : ℕ, n ≤ a → 0 < n →
    ∃ (k : Type) (_ : Field k) (_ : CharZero k) (_ : Algebra ℚ k)
      (_ : FiniteDimensional ℚ k) (Y : Scheme.{0}) (y : Y ⟶ ptSpec k)
      (u : ℕ) (admissible : Problem k → Prop)
      (target : ∀ T Z : Scheme.{0}, (Z ⟶ T) → Prop),
      HasEligibleWeilModels y (D * levelBound (16 * n) u) admissible ∧
      HasStratifications admissible target ∧ LangFor target ∧
      ∀ i : {i : ProductEntry a D // i.variety.dim = n},
        Nonempty (Presentation y (16 * n) u i.val.K (productOrder i.val))

theorem productColeman_of_presentations (actions : IntegralProductActions)
    (pres : ProductPresentations) : ProductColeman := by
  apply productColeman_of_dimensions
  intro a D n hn
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · apply finite_zero_orders
    intro i
    obtain ⟨f, hf⟩ := actions i.val.variety
    exact subsingleton_zero_order i.val i.property f hf
  obtain ⟨k, hk, hc, ha, hf, Y, y, u, admissible, target, models, geometry, lang, data⟩ :=
    pres a D n hn hpos
  letI : Field k := hk
  letI : CharZero k := hc
  letI : Algebra ℚ k := ha
  letI : FiniteDimensional ℚ k := hf
  exact finite_representatives_of_geometry (d := D) (N := 16 * n) (u := u)
    y models geometry lang
    (fun i : {i : ProductEntry a D // i.variety.dim = n} => i.val.K)
    (fun i => productOrder i.val) (fun i => i.val.degree)
    (fun i => Classical.choice (data i))

end Q473.DepthBridge
