import Q473Plus.Lie.ColumnBasis
import Q473Plus.Lie.ColumnFrame

namespace Q473Plus.Lie.Nearby
open Matrix

/-- A single lattice frame works simultaneously for every operator.
Only the valuation ring property of the DVR is used. -/
theorem integral_order_2267 {V F : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field F] [Algebra V F] [IsFractionRing V F] {n : ℕ}
    (Z : Submodule V (Fin n → F)) (fg : Z.FG)
    (full : ∀ i, Pi.single i (1 : F) ∈ Z) :
    ∃ P Q : Matrix (Fin n) (Fin n) F, Q * P = 1 ∧ P * Q = 1 ∧
      Z = Submodule.span V (Set.range (fun j => fun i => Q i j)) ∧
      ∀ A : Matrix (Fin n) (Fin n) F, (∀ w ∈ Z, A *ᵥ w ∈ Z) ↔
        ∀ i j, (P * A * Q) i j ∈ Set.range (algebraMap V F) := by
  obtain ⟨m,b,li,sp⟩ := column_basis Z fg
  obtain ⟨_,P,Q,hqp,hpq,hsp,_⟩ := column_frame Z b sp li full
  have col (j : Fin n) : (fun k => Q k j) ∈ Z := by
    rw [hsp]
    exact Submodule.subset_span (Set.mem_range_self j)
  -- Coordinate induction as in StableTrace.stable_trace.
  have coord (w : Fin n → F) (hw : w ∈ Z) (k : Fin n) :
      ∃ a : V, algebraMap V F a = (P *ᵥ w) k := by
    rw [hsp] at hw
    induction hw using Submodule.span_induction with
    | mem w h =>
      obtain ⟨j,rfl⟩ := h
      refine ⟨if k = j then 1 else 0,?_⟩
      change _ = (P * Q) k j
      rw [hpq,Matrix.one_apply]
      split <;> simp
    | zero => exact ⟨0,by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨s,hs⟩ := ha
      obtain ⟨t,ht⟩ := hb
      exact ⟨s+t,by rw [map_add,hs,ht,Matrix.mulVec_add,Pi.add_apply]⟩
    | smul a z _ h =>
      obtain ⟨s,hs⟩ := h
      refine ⟨a*s,?_⟩
      rw [map_mul,hs,Matrix.mulVec_smul]
      exact (Algebra.smul_def a ((P *ᵥ z) k)).symm
  refine ⟨P,Q,hqp,hpq,hsp,?_⟩
  intro A
  constructor
  · intro stable i j
    rw [Matrix.mul_assoc]
    exact coord _ (stable _ (col j)) i
  · intro entries w hw
    rw [hsp] at hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      choose a ha using fun i => show ∃ t : V, algebraMap V F t = (P * A * Q) i j
        from entries i j
      have decomp : A *ᵥ (fun k => Q k j) =
          ∑ i, a i • (fun k => Q k i) := by
        funext k
        change (A * Q) k j = _
        have back : Q * (P * A * Q) = A * Q := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hqp, one_mul]
        calc
          (A * Q) k j = (Q * (P * A * Q)) k j := by rw [back]
          _ = _ := by
            rw [Matrix.mul_apply, Finset.sum_apply]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Pi.smul_apply, Algebra.smul_def, ha, mul_comm]
      rw [decomp]
      exact Submodule.sum_mem Z fun i _ => Z.smul_mem (a i) (col i)
    | zero => simpa only [Matrix.mulVec_zero] using Z.zero_mem
    | add x y _ _ hx hy =>
      rw [Matrix.mulVec_add]
      exact Z.add_mem hx hy
    | smul a x _ hx =>
      rw [Matrix.mulVec_smul]
      exact Z.smul_mem a hx

#print axioms integral_order_2267
end Q473Plus.Lie.Nearby
