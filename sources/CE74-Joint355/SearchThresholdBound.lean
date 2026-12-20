import Q473Plus.Effect.NormalizedThreshold
import Q473Plus.Effect.FieldThreshold
namespace Q473Plus.Effect
open NumberField Matrix Height
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [Fintype J]
    [DecidableEq K] [Encodable I] [Encodable J] [DecidableEq I] [DecidableEq J]
    [Nonempty I] [Nonempty J] {m n a r : ℕ}


theorem logDiscBound (K : Type) [Field K] [NumberField K] (r D : ℕ)
    (disc : (NumberField.discr K).natAbs ≤ D) :
    Real.log (NumberField.discr K).natAbs / r ≤ Real.log D / r := by
  have hp := Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast disc)) (by positivity)

theorem normalize_cut_bound (K : Type) [Field K] [NumberField K] {h : ℝ}
    (r D : ℕ) (degree : r = Module.finrank ℚ K) (disc : (NumberField.discr K).natAbs ≤ D)
    (N : ℤ) (bound : h / r ≤ (h / r)/2 + Real.log (NumberField.discr K).natAbs / r + absoluteCut N D) :
    h ≤ h/2 + Real.log D / r + N := by
  have hr : 0 < r := degree.symm ▸ (Module.finrank_pos : 0 < Module.finrank ℚ K)
  have hd := lt_of_lt_of_le (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)) disc
  exact normalize_cut hr hd N (bound.trans
    (add_le_add (add_le_add le_rfl (logDiscBound K r D disc)) le_rfl))

section
local instance algebraicIntBound : Algebra.IsAlgebraic ℤ K := ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (.of_finite ℚ x)⟩
theorem field_exceptional_bound (r D : ℕ) (degree : r = Module.finrank ℚ K)
    (disc : (NumberField.discr K).natAbs ≤ D)
    {X : Type*} [TopologicalSpace X] [PreirreducibleSpace X]
    (rational : X → Prop) (aux : Set X) (ca : IsClosed aux) (na : auxᶜ.Nonempty)
    (H : X → I → K) (T : X → J → K) (P : X → Fin n → K)
    (ha : 0 < a) (A : Matrix (Fin m) (Fin a → Fin n) K)
    (B : Matrix (Fin a → Fin n) (Fin m) K) (right : A * B = 1)
    (v : I × J → Fin m → K) (ev : X → (Fin m → K) →ₗ[K] K)
    (columns : ∀ x, rational x → ∀ w, ev x (fun i => A i w) = ∏ j, P x (w j))
    (products : ∀ x ∉ aux, rational x → H x ≠ 0 ∧ T x ≠ 0 ∧
      ∃ s : K, s ≠ 0 ∧ ∀ i j, ev x (v (i,j)) = s * (H x i * T x j ^ a))
    (E : Set X) (ce : IsClosed E) (ne : Eᶜ.Nonempty)
    (vojta : ∀ x ∉ E, rational x → logHeight (P x) - logHeight (T x) ≤
      (logHeight (P x) - logHeight (T x))/2 +
      Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K + productThreshold B v D r) :
    IsClosed (aux ∪ E) ∧ (aux ∪ E)ᶜ.Nonempty ∧ {x | rational x} ⊆ aux ∪ E := by
  subst r
  have hd := lt_of_lt_of_le (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)) disc
  refine products_computed rational aux ca na H T P ha A B right v ev columns products
    D (Module.finrank ℚ K) hd Module.finrank_pos (NumberField.totalWeight_eq_finrank K) E ce ne ?_
  intro x hx hr
  exact (vojta x hx hr).trans (add_le_add (add_le_add le_rfl (logDiscBound K _ D disc)) le_rfl)
end
#print axioms field_exceptional_bound
#print axioms normalize_cut_bound
end Q473Plus.Effect
