import Q473Plus.Effect.RecipeTransport
namespace Q473Plus.Effect.Payload
open NumberField
variable {K L : Type} [Field K] [NumberField K] [Field L] [CharZero L]
    [Algebra K L] [Algebra.IsAlgebraic ℚ L]

structure Fibre (L : Type) [Field L] where
  V : Type
  [add : AddCommGroup V]
  [module : Module L V]
  n : ℕ
  s : Fin n → V

attribute [instance] Fibre.add Fibre.module

noncomputable def Fibre.height (G : Fibre L) :=
  coordHeight (Classical.epsilon (· ∈ fibreLists (L := L) G.s))

theorem descend_height (ext : NormalizedExtension) (α : K) (xs : List K)
    (p : HeightCode) (N : ℤ) (P Q : Fibre L)
    (hp : recipeEval (algebraMap K L α) (xs.map (algebraMap K L)) p.1 ⊆
      fibreLists (L := L) P.s)
    (hq : recipeEval (algebraMap K L α) (xs.map (algebraMap K L)) p.2 ⊆
      fibreLists (L := L) Q.s)
    (bound : P.height - Q.height ≤
      Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K +
      ((1/2 : ℚ) : ℝ) * (P.height - Q.height) + N)
    (u : List K) (hu : u ∈ recipeEval α xs p.1) (v : List K) (hv : v ∈ recipeEval α xs p.2) :
    let h := (listHeight u - listHeight v) / Module.finrank ℚ K
    h ≤ (1:ℝ)/2 * h + Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K + N := by
  have ep : P.height = listHeight u / Module.finrank ℚ K :=
    chosen_height ext P.s u (hp (recipe_transport α xs u _ hu))
  have eq : Q.height = listHeight v / Module.finrank ℚ K :=
    chosen_height ext Q.s v (hq (recipe_transport α xs v _ hv))
  rw [ep,eq,← sub_div] at bound
  push_cast at bound
  rw [add_comm (Real.log _ / _)] at bound
  exact bound
end Q473Plus.Effect.Payload
