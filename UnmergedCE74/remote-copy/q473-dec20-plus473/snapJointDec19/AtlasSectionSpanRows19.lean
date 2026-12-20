import AtlasSectionDualTest19
import AtlasSectionTestList19
import AtlasSectionDerivativeDual19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query KaehlerDifferential MvPolynomial
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K L Ω R : Type} [Field K] [Field L] [Field Ω] [CommRing R]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [Algebra L R] [IsAlgClosed Ω] {b c m : ℕ}

theorem span_rows19 {n : ℕ} (x : Fin b → R) (f : Fin m → Fin b)
    (J : Fin n → Fin b → R) (B : Fin b → Fin n → R) (V : Fin b → Fin m → R)
    (hJ : ∀ t, ∑ j, J t j • D L R (x j) = 0)
    (hc : ∀ i j, (∑ t, B i t * J t j) + (∑ k, V i k * (if j=f k then 1 else 0)) =
        if j=i then 1 else 0) :
    ∀ z ∈ Set.range x, D L R z ∈
        Submodule.span R (Set.range (fun j => D L R (x (f j)))) := by
  apply coordinate_span19 x f V
  intro i
  have hsum {a : ℕ} (u : Fin a → R) (W : Fin a → Fin b → R) :
      (∑ j, (∑ t, u t * W t j) • D L R (x j)) =
        ∑ t, u t • (∑ j, W t j • D L R (x j)) := by
    simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
    rw [Finset.sum_comm]
  calc
    D L R (x i) =
        ∑ j, (if j = i then (1 : R) else 0) • D L R (x j) := by
          simp [ite_smul]
    _ = ∑ j, ((∑ t, B i t * J t j) +
          (∑ k, V i k * (if j = f k then 1 else 0))) •
            D L R (x j) := by
          exact Finset.sum_congr rfl fun j _ =>
            congrArg (fun c : R => c • D L R (x j)) (hc i j).symm
    _ = ∑ j, V i j • D L R (x (f j)) := by
          simp only [add_smul, Finset.sum_add_distrib]
          rw [hsum (B i) J,
            hsum (V i) (fun k j => if j = f k then 1 else 0)]
          simp [hJ, ite_smul]
#print axioms span_rows19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
