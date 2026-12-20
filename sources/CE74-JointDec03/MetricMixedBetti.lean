import MetricBettiOrigin

namespace Q473Plus.Effect.RankTables
open Module

theorem realAdj_of_mixed_lattice
    {E S T D : Type} [Ring E] [StarRing E]
    [AddCommGroup S] [Module ℝ S] [AddCommGroup T] {n : ℕ}
    (form : S →ₗ[ℝ] Dual ℝ S) (op : E →+* Module.End ℝ S)
    (r : E →+* Module.End ℤ T)
    (bInt : T ≃ₗ[ℤ] (Fin n → ℤ)) (wReal : Basis (Fin n) ℝ S)
    (inc : T →+ S) (matchInt : ∀ j, inc (bInt.symm (Pi.single j 1)) = wReal j)
    (compatible : ∀ y t, inc (r y t) = op y (inc t))
    (p : T → D) (dual : E → D → D) (mixed : T → D → ℝ)
    (evaluate : ∀ t s, mixed t (p s) = form (inc t) (inc s))
    (natural : ∀ a t z, mixed (r a t) z = mixed t (dual a z))
    (rosati : ∀ a s, dual a (p s) = p (r (star a) s)) :
    ∀ a x y, form (op a x) y = form x (op (star a) y) := by
  intro a
  have lattice (t s : T) :
      form (op a (inc t)) (inc s) = form (inc t) (op (star a) (inc s)) := by
    rw [← compatible, ← compatible, ← evaluate, natural, rosati, evaluate]
  have first (t : T) : form (op a (inc t)) = (form (inc t)).comp (op (star a)) := by
    apply wReal.ext
    intro j
    rw [← matchInt j]
    exact lattice t _
  intro x y
  have rows : form.comp (op a) = (form.flip.comp (op (star a))).flip := by
    apply wReal.ext
    intro j
    rw [← matchInt j]
    exact first _
  exact DFunLike.congr_fun (DFunLike.congr_fun rows x) y

#print axioms realAdj_of_mixed_lattice
end Q473Plus.Effect.RankTables
