import Q473Plus.Lie.ColumnBasis
import Q473Plus.Lie.ColumnFrame
import Q473Plus.Lie.OrderStable

namespace Q473Plus.Lie.Nearby
open Matrix
variable {V F I D : Type} [CommRing V] [IsDomain V] [ValuationRing V]
  [Field F] [Algebra V F] [IsFractionRing V F] [Fintype D] [DecidableEq D]

theorem stable_coordinates [Finite I] (y : I → Matrix D D F)
    (one : (1 : Matrix D D F) ∈ Submodule.span V (Set.range y))
    (closed : ∀ A ∈ Submodule.span V (Set.range y), ∀ B ∈ Submodule.span V (Set.range y),
      A * B ∈ Submodule.span V (Set.range y)) :
    ∃ P Q : Matrix D D F, Q * P = 1 ∧ P * Q = 1 ∧
      ∀ A ∈ Submodule.span V (Set.range y), ∃ B : Matrix D D V,
        (algebraMap V F).mapMatrix B = P * A * Q := by
  let Z := columnLattice V y
  have fg : Z.FG := column_fg y
  have full : ∀ i, Pi.single i (1 : F) ∈ Z := standard_mem y one
  obtain ⟨m,b,li,sp⟩ := column_basis Z fg
  obtain ⟨_,P,Q,hqp,hpq,hsp,_⟩ := column_frame Z b sp li full
  have coord (w : D → F) (hw : w ∈ Z) (k : D) :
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
  refine ⟨P,Q,hqp,hpq,?_⟩
  intro A hA
  have entries (i j : D) : ∃ a : V, algebraMap V F a = (P * (A * Q)) i j := by
    have hj : (fun k => Q k j) ∈ Z := by
      rw [hsp]
      exact Submodule.subset_span (Set.mem_range_self j)
    exact coord _ (column_stable y closed hA hj) i
  choose a ha using entries
  refine ⟨Matrix.of a,?_⟩
  rw [Matrix.mul_assoc]
  exact Matrix.ext ha
end Q473Plus.Lie.Nearby
