import ChartUnits
import Cartier473Stalk

open AlgebraicGeometry
namespace Cartier473

theorem frame12 {X : Scheme.{0}} (I : X.IdealSheafData) (x : X)
    {ι : Type*} (U : ι → X.affineOpens) (hx : ∀ i, x ∈ (U i).1)
    (a : ι → X.presheaf.stalk x)
    (gen : ∀ i, Ideal.map (X.presheaf.germ (U i).1 x (hx i)).hom
      (I.ideal (U i)) = Ideal.span {a i})
    (reg : ∀ i, Function.Injective (fun t : X.presheaf.stalk x => a i * t))
    (N : ℕ) :
    ∃ u : ι → ι → (X.presheaf.stalk x)ˣ,
      (∀ i j, a j = a i * (u i j : X.presheaf.stalk x)) ∧
      (∀ i j k, u i k = u i j * u j k) ∧
      (∀ i j k, (u i k) ^ (2 * N) = (u i j) ^ (2 * N) * (u j k) ^ (2 * N)) := by
  have units (i j : ι) :
      ∃ u : (X.presheaf.stalk x)ˣ, a j = a i * (u : X.presheaf.stalk x) := by
    have eq := (gen i).symm.trans ((I.cartier473_germ_eq
      (U := U i) (V := U j) (hx i) (hx j)).trans (gen j))
    exact (chartUnitUnique (reg i) eq).exists
  choose u hu using units
  have coc (i j k : ι) := chartUnitCocycle (reg i) (hu i j) (hu j k) (hu i k)
  refine ⟨u, hu, coc, ?_⟩
  intro i j k
  rw [coc i j k, mul_pow]

end Cartier473
