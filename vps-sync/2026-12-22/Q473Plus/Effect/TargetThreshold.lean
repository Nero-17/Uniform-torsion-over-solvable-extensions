import Q473Plus.Effect.TargetEvaluation
namespace Q473Plus.Effect
open NumberField Height
variable {K S J X Ω : Type} [Field K] [NumberField K] [Field S] [Algebra K S]
    [Field Ω] [Algebra K Ω] [TopologicalSpace X] [PreirreducibleSpace X]
    [Fintype J] [Encodable J] [DecidableEq J] [DecidableEq K] {a b c l r : ℕ}

local instance targetAlg : Algebra.IsAlgebraic ℤ K :=
  ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (.of_finite ℚ x)⟩

def targetThreshold (U : Fin l × (J × Fin l) → (Fin a → Fin (b+c) → Fin l) → K)
    (M : Fin r → Matrix (Fin r) (Fin r) ℤ) : ℤ :=
  computedThreshold (fun z => indexedArray (U z)) a (traceDiscriminant M) r

set_option maxHeartbeats 400000 in
theorem target_exceptional (basis : Module.Basis (Fin r) ℤ (𝓞 K))
    (M : Fin r → Matrix (Fin r) (Fin r) ℤ)
    (table : ∀ i, M i = Algebra.leftMulMatrix basis (basis i))
    (A : J → Subalgebra K S) (h t : J → Sˣ)
    (idx : X → J) (ev : ∀ x, A (idx x) →ₐ[K] Ω)
    (rat : X → Prop) (v : ∀ x : {x // rat x}, A (idx x.val) →ₐ[K] K)
    (compat : ∀ x : {x // rat x}, ∀ u, ev x.val u = algebraMap K Ω (v x u))
    (H : Fin l → S × (∀ j, A j)) (hh : ∀ i, H i ∈ tupleSpace A h t (1,0))
    (pivot : ∀ j, ∃ i, (H i).1 = (↑(h j) : S)⁻¹)
    (s : S × (∀ j, A j)) (hs : s ∈ tupleSpace A h t (-1,a)) (ha : 0 < a)
    (T : J → S × (∀ j, A j)) (ht : ∀ j, T j ∈ tupleSpace A h t (b,-1))
    (units : ∀ j, IsUnit ((T j).2 j))
    (U : Fin l × (J × Fin l) → (Fin a → Fin (b+c) → Fin l) → K)
    (eq : ∀ i j q, ∑ w, U (i,j,q) w • (∏ k, ∏ u, (H (w k u)).1) =
      s.1 * ((H i).1 * ((T j).1 * (H q).1 ^ c)^a))
    (aux : Set X) (ca : IsClosed aux) (na : auxᶜ.Nonempty)
    (nz : ∀ x ∉ aux, tupleEval A (idx x) (ev x) s ≠ 0)
    (E : Set X) (ce : IsClosed E) (ne : Eᶜ.Nonempty)
    (vojta : ∀ x : {x // rat x}, x.val ∉ E →
      let e := tupleEval A (idx x.val) (v x)
      let height := logHeight (fun w : Fin (b+c) → Fin l => ∏ k, e (H (w k))) -
        logHeight (fun z : J × Fin l => e (T z.1) * e (H z.2)^c)
      height ≤ height/2 + Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K +
        targetThreshold (b := b) (c := c) U M) :
    IsClosed (aux ∪ E) ∧ (aux ∪ E)ᶜ.Nonempty ∧ {x | rat x} ⊆ aux ∪ E := by
  classical
  obtain ⟨x₀,_⟩ := id na
  have : Nonempty J := ⟨idx x₀⟩
  have : Nonempty (Fin l) := (pivot (idx x₀)).nonempty
  let e := fun x => if hr : rat x then (tupleEval A (idx x) (v ⟨x,hr⟩)).toLinearMap
    else (0 : (S × (∀ j, A j)) →ₗ[K] K)
  have hd := traceDiscriminant_eq basis M table
  have hw := weight_basis basis
  refine computed_exceptional rat aux ca na (fun x => e x ∘ H)
    (fun x z => e x (T z.1) * e x (H z.2)^c)
    (fun x (w : Fin (b+c) → Fin l) => ∏ k, e x (H (w k))) ha
    (fun z => indexedArray (U z)) (fun z => by rw [indexedArray_eq]; exact wordForm_degree _)
    ?_ (traceDiscriminant M) r ?_ ?_ hw E ce ne ?_
  · intro x hx hr
    have eh : e x = (tupleEval A (idx x) (v ⟨x,hr⟩)).toLinearMap := by simp [e,hr]
    rw [eh]
    have co := tuple_compatible A idx ev rat v compat
    have coord := tuple_coordinates A h t idx ev H hh pivot
    have hq := rational_nonzero rat (fun y => tupleEval A (idx y.val) (v y))
      (fun y => tupleEval A (idx y) (ev y)) co H coord ⟨x,hr⟩
    obtain ⟨q,hqq⟩ := hq
    refine ⟨fun bad => hqq (congrFun bad q),twist_nonzero A H T units _ (v ⟨x,hr⟩) ⟨q,hqq⟩ c,
      tupleEval A (idx x) (v ⟨x,hr⟩) s,?_,?_⟩
    · intro bad
      exact nz x hx ((co ⟨x,hr⟩ s).trans (by rw [bad,map_zero]))
    · rintro i ⟨j,q'⟩
      exact target_evaluation (a := a) (b := b) (c := c) A h t H hh s (T j) hs (ht j) i q' (U (i,j,q')) (eq i j q') (tupleEval A (idx x) (v ⟨x,hr⟩))
  · rw [hd]; exact Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  · rw [← hw]; exact NumberField.totalWeight_pos K
  · intro x hx hr
    have hv := vojta ⟨x,hr⟩ hx
    rw [← NumberField.totalWeight_eq_finrank,hw,← hd] at hv
    simp only [e,dif_pos hr]
    exact hv
end Q473Plus.Effect
