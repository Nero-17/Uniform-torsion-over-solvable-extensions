import RankBasis08
import Q473.ModelBridge.Coordinates
import TraceMarked04
import Coker
import Q473Plus.Lie.Multiplicity
import Q473Plus.Lie.FrameDenom
import Q473Plus.Lie.OrderAction
import Q473Plus.Lie.NearbyForbid
namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model Q473.ModelBridge

theorem traceUnits12 {d : ℕ} {B F R H₀ : Type} [Field F] [Ring R]
    [Module.Free ℤ R] [Module.Finite ℤ R] [AddCommGroup H₀]
    {m D : B → ℕ} (e : (Σ l, Fin (m l) × Fin (D l)) ≃ Fin d)
    (ρ : R →+* Module.End ℤ H₀) (base : H₀ ≃ₗ[ℤ] (Fin d → ℤ))
    (P Q : Matrix (Fin d) (Fin d) F)
    (h : ∀ l k, blockUnit e F l k k ∈ Submodule.span F (Set.range (fun j =>
      P * (matrixAction ρ base (Module.finBasis ℤ R j)).map (Int.castRingHom F) * Q))) :
    ∃ coeff : ∀ l, Fin (D l) → Fin (Module.finrank ℤ R) → F,
      ∀ l k, blockUnit e F l k k =
        P * (∑ j, coeff l k j • (matrixAction ρ base (Module.finBasis ℤ R j)).map
          (Int.castRingHom F)) * Q := by
  classical
  let T := fun j : Fin (Module.finrank ℤ R) =>
    P * (matrixAction ρ base (Module.finBasis ℤ R j)).map (Int.castRingHom F) * Q
  have expand (l : B) (k : Fin (D l)) : ∃ c : Fin (Module.finrank ℤ R) → F,
      ∑ j, c j • T j = blockUnit e F l k k := by
    refine Submodule.span_induction (p := fun x _ => ∃ c : Fin (Module.finrank ℤ R) → F,
      ∑ j, c j • T j = x) ?_ ?_ ?_ ?_ (h l k)
    · rintro x ⟨j,rfl⟩
      refine ⟨fun i => if i = j then 1 else 0, ?_⟩
      simp [T, ite_smul]
    · exact ⟨fun _ => 0, by simp⟩
    · rintro x y _ _ ⟨a,ha⟩ ⟨b,hb⟩
      refine ⟨fun i => a i + b i, ?_⟩
      simp only [add_smul, Finset.sum_add_distrib, ha, hb]
    · rintro r x _ ⟨a,ha⟩
      refine ⟨fun i => r * a i, ?_⟩
      rw [← ha, Finset.smul_sum]
      simp only [mul_smul]
  choose coeff hc using expand
  refine ⟨coeff, ?_⟩
  intro l k
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact (hc l k).symm

end Q473Plus.Lie.Nearby

