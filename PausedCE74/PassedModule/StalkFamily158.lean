import UnitOverlap146
import Transition150
namespace Cartier473
theorem stalkFamily158 {R κ : Type*} [CommRing R] (I : Ideal R) (g : κ → R)
    (gen : ∀ i, I = Ideal.span ({g i} : Set R))
    (reg : ∀ i, Function.Injective (fun t : R => g i * t)) :
    ∃! u : κ → κ → Rˣ,
      (∀ i j, g i = (u i j : R) * g j) ∧
      (∀ i j k, u i k = u i j * u j k) ∧
      (∀ i, u i i = 1) ∧
      (∀ i j, u j i = (u i j)⁻¹) := by
  classical
  have hex (i j : κ) := overlapUnit146 ((gen i).symm.trans (gen j)) (reg i)
  choose u hu using (fun i j => (hex i j).exists)
  refine ⟨u, ?_, ?_⟩
  · have coc : ∀ i j k, u i k = u i j * u j k := by
      intro i j k
      exact transitionCocycle150 (reg k) (hu i j) (hu j k) (hu i k)
    have diag : ∀ i, u i i = 1 := by
      intro i
      exact (hex i i).unique (hu i i) (by simp)
    refine ⟨hu, coc, diag, ?_⟩
    intro i j
    have e := (coc i j i).symm.trans (diag i)
    calc
      u j i = (u i j)⁻¹ * (u i j * u j i) := by simp
      _ = (u i j)⁻¹ := by rw [e, mul_one]
  · intro v hv
    funext i j
    exact (hex i j).unique (hv.1 i j) (hu i j)
end Cartier473
