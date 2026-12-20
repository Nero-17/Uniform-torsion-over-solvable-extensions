import Q473Plus.Lie.RepSpec
import Q473Plus.Lie.VectorLift
import ExactJoinLie19Actual
namespace Q473Plus.Lie.Grid.Model

def treeRepBound (d : ℕ) (gen : ∀ r, GenericMinors (RepVar r d)) : ℕ :=
  (Finset.range (d^2+1)).sup fun r => treePrecision (gen r) (repSystem r d (d^2))

theorem treeRepBound_le {r d : ℕ} (gen : ∀ k, GenericMinors (RepVar k d)) (h : r ≤ d^2) :
    treePrecision (gen r) (repSystem r d (d^2)) ≤ treeRepBound d gen :=
  Finset.le_sup (f := fun k => treePrecision (gen k) (repSystem k d (d^2)))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
open Greenberg Matrix
variable {r d p : ℕ} [Fact p.Prime]

theorem tree_rep_lift (gen : ∀ k, GenericMinors (RepVar k d)) (rank : r ≤ d^2) (x : RepVar r d → ℤ_[p])
    (rep : ∀ u v, repLin (matrices x) (op (evRep x) repB u v) =
        repLin (matrices x) u * repLin (matrices x) v -
        repLin (matrices x) v * repLin (matrices x) u)
    {n : ℕ} (hn : 0 < n)
    (deep : ∀ j, ∀ y ∈ layer (op (evRep x) repB) ⊤ (d^2),
        (p : ℤ_[p])^(treeRepBound d gen * n) ∣ (repLin (matrices x) y *ᵥ vectorAt x) j) :
    ∃ z : RepVar r d → ℤ_[p],
      (∀ i, ∃ Z : Mat d p, matrices z i - matrices x i = (p : ℤ_[p])^n • Z) ∧
      (∀ i, (p : ℤ_[p])^n ∣ vectorAt x i - vectorAt z i) ∧
      (∀ u v, repLin (matrices z) (op (evRep z) repB u v) =
        repLin (matrices z) u * repLin (matrices z) v -
        repLin (matrices z) v * repLin (matrices z) u) ∧
      ∀ y ∈ layer (op (evRep z) repB) ⊤ (d^2), repLin (matrices z) y *ᵥ vectorAt z = 0 := by
  let F := repSystem r d (d^2)
  have sol : ∀ P ∈ F, (p : ℤ_[p])^(treePrecision (gen r) F*n) ∣ valueAt x P := by
    apply (repSystem_iff x (d^2) (fun a => (p : ℤ_[p])^(treePrecision (gen r) F*n) ∣ a)).mpr
    constructor
    · intro i j a b
      rw [(rep_relation x).mpr rep i j a b]
      exact dvd_zero _
    · intro w hw a
      exact (pow_dvd_pow _ (Nat.mul_le_mul_right n (treeRepBound_le gen rank))).trans
        (deep a _ (word_mem (evRep x) repB (d^2) w hw))
  obtain ⟨z,hz,eq⟩ := (treePrecision_spec (gen r) F).2 p n hn x sol
  refine ⟨z,?_,?_,rep_zero z (d^2) eq⟩
  · intro i
    exact mat_sub_eq_pow_smul (fun a b => hz (.inr (.inl (i,a,b))))
  · intro i
    exact dvd_sub_comm.mp (hz (.inr (.inr i)))
end Q473Plus.Lie.Grid.Model

