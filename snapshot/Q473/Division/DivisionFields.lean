import Q473.Division.VarietyTower
import Q473.Variety.Descent
import Q473.Variety.Open

noncomputable section
open Q473.Variety IntermediateField

namespace Q473.Division

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (p : ℕ) [Fact p.Prime]

theorem primeRootsField_eq_adjoin :
    primeRootsField K p = IntermediateField.adjoin K {ζ : AlgebraicClosure K | ζ ^ p = 1} := by
  unfold primeRootsField
  rw [ker_primeCyclotomic_eq_fixingSubgroup, InfiniteGalois.fixedField_fixingSubgroup]

theorem divisionKernel_closed (hfin : ∀ n, Finite (geomLayer A.Points p n)) :
    IsClosed (divisionKernel (torsionAction A p) : Set (Field.absoluteGaloisGroup K)) := by
  letI := hfin
  have heq : (divisionKernel (torsionAction A p) : Set (Field.absoluteGaloisGroup K)) =
      ⋂ n, ((torsionAction A p n).ker : Set (Field.absoluteGaloisGroup K)) := by
    ext s
    exact (Subgroup.mem_iInf).trans Set.mem_iInter.symm
  rw [heq]
  exact isClosed_iInter fun n => geomLayerAction_ker_isClosed
    (Field.absoluteGaloisGroup K) A.Points p n (A.point_stabilizer_isOpen)

/-- Characterisation by genuine field-valued points. -/
theorem divisionField_le_iff (hfin : ∀ n, Finite (geomLayer A.Points p n))
    (E : IntermediateField K (AlgebraicClosure K)) :
    divisionField A p ≤ E ↔
      ∀ (n : ℕ) (x : A.Points), p^(n+1) • x = 0 → x ∈ (A.toGeometric E).range := by
  constructor
  · intro h n x hx
    apply (A.mem_range_toGeometric_iff E x).mpr
    intro σ hσ
    have hmem := IntermediateField.fixingSubgroup_le h hσ
    change σ ∈ (fixedField (divisionKernel (torsionAction A p))).fixingSubgroup at hmem
    have hpoint : (show Field.absoluteGaloisGroup K from σ) ∈
        divisionKernel (torsionAction A p) :=
      (fixingSubgroup_fixedField_of_isClosed (K := K) (L := AlgebraicClosure K)
        (divisionKernel (torsionAction A p)) (divisionKernel_closed A p hfin)).le hmem
    have hker : (show Field.absoluteGaloisGroup K from σ) ∈ (torsionAction A p n).ker :=
      (iInf_le (fun j => (torsionAction A p j).ker) n :
        divisionKernel (torsionAction A p) ≤ (torsionAction A p n).ker) hpoint
    exact congrArg (fun t : Equiv.Perm (geomLayer A.Points p n) =>
      (t ⟨x, hx⟩).val) (MonoidHom.mem_ker.mp hker)
  · intro h
    rw [← InfiniteGalois.fixedField_fixingSubgroup E]
    apply IntermediateField.fixedField_le
    intro σ hσ
    change (show Field.absoluteGaloisGroup K from σ) ∈ ⨅ n, (torsionAction A p n).ker
    refine Subgroup.mem_iInf.mpr (fun n => MonoidHom.mem_ker.mpr ?_)
    apply Equiv.ext
    intro x
    exact Subtype.ext ((A.mem_range_toGeometric_iff E x.val).mp (h n x.val x.property) σ hσ)

end Q473.Division
