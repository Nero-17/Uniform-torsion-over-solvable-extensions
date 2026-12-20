import SearchThresholdBound
namespace Q473Plus.Effect
open NumberField Matrix Height
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [Fintype J]
    [DecidableEq K] [Encodable I] [Encodable J] [DecidableEq I] [DecidableEq J]
    [Nonempty I] [Nonempty J] {m n a r : ℕ}

theorem normalize_cut_bound_actual (K : Type) [Field K] [NumberField K] {h : ℝ}
    (r D : ℕ) (degree : r = Module.finrank ℚ K) (disc : (NumberField.discr K).natAbs ≤ D)
    (N : ℤ) (bound : h / r ≤ (h / r)/2 + Real.log (NumberField.discr K).natAbs / r + absoluteCut N D) :
    h ≤ h/2 + Real.log (NumberField.discr K).natAbs / r + N := by
  have hr : 0 < r := by rw [degree]; exact Module.finrank_pos
  have cut : absoluteCut N D ≤ absoluteCut N (NumberField.discr K).natAbs := by
    unfold absoluteCut
    exact min_le_min le_rfl (neg_le_neg (by exact_mod_cast disc))
  exact normalize_cut hr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)) N
    (bound.trans (add_le_add le_rfl (by exact_mod_cast cut)))

section
local instance algebraicIntActual : Algebra.IsAlgebraic ℤ K := ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (.of_finite ℚ x)⟩
theorem field_exceptional_absolute_bound (r D : ℕ) (degree : r = Module.finrank ℚ K)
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
    (vojta : ∀ x ∉ E, rational x → (logHeight (P x) - logHeight (T x)) / r ≤
      ((logHeight (P x) - logHeight (T x)) / r)/2 +
      Real.log (NumberField.discr K).natAbs / r + absoluteCut (productThreshold B v D r) D) :
    IsClosed (aux ∪ E) ∧ (aux ∪ E)ᶜ.Nonempty ∧ {x | rational x} ⊆ aux ∪ E := by
  refine field_exceptional_bound r D degree disc rational aux ca na H T P ha A B right v ev
    columns products E ce ne ?_
  intro x hx hrat
  have step := normalize_cut_bound_actual K (h := logHeight (P x) - logHeight (T x))
    r D degree disc (productThreshold B v D r) (vojta x hx hrat)
  rw [← degree]
  exact step
end
#print axioms normalize_cut_bound_actual
#print axioms field_exceptional_absolute_bound
end Q473Plus.Effect
