import Q473Plus.Effect.ChartThresholdZero
import SearchThresholdActual
import SearchBoundTargetThreshold
namespace Q473Plus.Effect
open NumberField Height
variable {K S J X Ω : Type} [Field K] [NumberField K] [Field S] [Algebra K S]
    [Field Ω] [Algebra K Ω] [TopologicalSpace X] [PreirreducibleSpace X]
    [Fintype J] [Encodable J] [DecidableEq J] [DecidableEq K] {a b c l r : ℕ}

set_option maxHeartbeats 400000 in
theorem chart_threshold_zeroDisc (basis : r = Module.finrank ℚ K)
    (M : Fin r → Matrix (Fin r) (Fin r) ℤ)
    (table : (NumberField.discr K).natAbs ≤ traceDiscriminant M)
    (A : J → Subalgebra K S) (h t : J → Sˣ)
    (H : Fin l → S × (∀ j, A j)) (hh : ∀ i, H i ∈ tupleSpace A h t (1,0))
    (pivot : ∀ j, ∃ i, (H i).1 = (↑(h j) : S)⁻¹)
    (s : S × (∀ j, A j)) (hs : s ∈ tupleSpace A h t (-1,a)) (ha : 0 < a)
    (T : J → S × (∀ j, A j)) (ht : ∀ j, T j ∈ tupleSpace A h t (b,-1))
    (units : ∀ j, IsUnit ((T j).2 j))
    (U : Fin l × (J × Fin l) → (Fin a → Fin (b+c) → Fin l) → K)
    (eq : ∀ i j q, ∑ w, U (i,j,q) w • (∏ k, ∏ u, (H (w k u)).1) =
      s.1 * ((H i).1 * ((T j).1 * (H q).1 ^ c)^a))

    (i : J) (v : A i →ₐ[K] K)
    (bound : let height := pairHeight A H T b c i v
             height / Module.finrank ℚ K ≤ (height / Module.finrank ℚ K) / 2 +
               Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K +
               absoluteCut (targetThreshold (b := b) (c := c) U M) (traceDiscriminant M)) :
    v (s.2 i) = 0 := by
  by_contra nz
  have norm := normalize_cut_bound_actual K _ _ rfl table _ bound
  have z := target_exceptionalDisc (X := Unit) (Ω := K) (b := b) (c := c) basis M table A h t
    (fun _ => i) (fun _ => v) (fun _ => True) (fun _ => v) (fun _ _ => rfl)
    H hh pivot s hs ha T ht units U eq ∅ isClosed_empty ⟨(),by simp⟩
    (fun _ _ => nz) ∅ isClosed_empty ⟨(),by simp⟩ (fun _ _ => norm)
  simpa using z.2.2 (show () ∈ {x : Unit | True} from trivial)
end Q473Plus.Effect
