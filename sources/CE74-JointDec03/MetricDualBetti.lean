import MetricMixedBetti

namespace Q473Plus.Effect.RankTables
open Module

theorem realAdj_of_integral_dual
    {E S T : Type} [Ring E] [StarRing E]
    [AddCommGroup S] [Module ℝ S] [AddCommGroup T] {n : ℕ}
    (form : S →ₗ[ℝ] Dual ℝ S) (op : E →+* Module.End ℝ S)
    (r : E →+* Module.End ℤ T)
    (bInt : T ≃ₗ[ℤ] (Fin n → ℤ)) (wReal : Basis (Fin n) ℝ S)
    (inc : T →+ S) (matchInt : ∀ j, inc (bInt.symm (Pi.single j 1)) = wReal j)
    (compatible : ∀ y t, inc (r y t) = op y (inc t))
    (p : T ≃ₗ[ℤ] Dual ℤ T)
    (evaluate : ∀ t s, ((p s t : ℤ) : ℝ) = form (inc t) (inc s))
    (rosati : ∀ a s, r (star a) s = p.symm ((p s).comp (r a))) :
    ∀ a x y, form (op a x) y = form x (op (star a) y) := by
  refine realAdj_of_mixed_lattice form op r bInt wReal inc matchInt compatible
    (fun t => p t) (fun a z => z.comp (r a)) (fun t z => ((z t : ℤ) : ℝ))
    evaluate (fun _ _ _ => rfl) ?_
  intro a s
  rw [rosati, LinearEquiv.apply_symm_apply]

#print axioms realAdj_of_integral_dual
end Q473Plus.Effect.RankTables
