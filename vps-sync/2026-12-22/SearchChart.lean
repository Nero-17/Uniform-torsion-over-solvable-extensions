import SearchSplit
import SearchLeafTree

namespace Q473Plus.Effect.FiniteProof
open Atlas Atlas.Query

variable {R k Ω α : Type} [Field k] [Field Ω] [Algebra k Ω] {p r : ℕ}
    (c : R → k) (one : R) (ho : c one = 1)
    (solve : Query R Empty → Bool)
    (correct : ∀ q, solve q = true ↔ holds c q (Empty.elim : Empty → Ω))
    (chart : α → Query R (Fin r ⊕ Fin p))

def chartCheck (a : α) (u : Instruction α) (_ : ℕ) : Bool :=
  match u with
  | .leaf d => solve (fibreLeaf one (chart a) d)
  | .split l b => solve (splitQuery one (chart a) (chart l) (chart b))
  | _ => false

def chartOccurs (Ω : Type) [Field Ω] [Algebra k Ω] (a : α) (m : ℕ) : Prop :=
  ∃ (x : Fin p → Ω) (v : Fin m → Fin r → Ω), Function.Injective v ∧
    ∀ i, holds c (chart a) (Sum.elim (v i) x)

include ho correct in
theorem chart_safe (a : α) (u : Instruction α) (t : ℕ)
    (ok : chartCheck one solve chart a u t = true)
    (m : ℕ) (h : chartOccurs c chart Ω a m) :
    sampleCheck (chartOccurs c chart Ω) m u := by
  classical
  obtain ⟨x,v,inj,mem⟩ := h
  cases u with
  | leaf d => exact fibreLeaf_sound c one ho solve correct (chart a) d ok x v inj mem
  | split l b =>
    have cov := (splitQuery_spec c one ho (chart a) (chart l) (chart b)).mp
      ((correct _).mp ok) x
    have part (y : α) (s : Finset (Fin m))
        (hs : ∀ i ∈ s, holds c (chart y) (Sum.elim (v i) x)) :
        chartOccurs c chart Ω y s.card := by
      let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
      exact ⟨x,fun i => v (e i).val,inj.comp (Subtype.val_injective.comp e.injective),
        fun i => hs _ (e i).property⟩
    let P := fun i => holds c (chart l) (Sum.elim (v i) x)
    refine ⟨_,_,Or.inr (part l (Finset.univ.filter P) (fun _ h => (Finset.mem_filter.mp h).2)),
      Or.inr (part b (Finset.univ.filter (fun i => ¬ P i))
        (fun i h => (cov (v i) (mem i)).resolve_left (Finset.mem_filter.mp h).2)),?_⟩
    rw [Finset.card_filter_add_card_filter_not]
    simp
  | restrict | branches | extend | project => contradiction

variable [DecidableEq α] [Encodable α]

include ho correct in
theorem chart_result {K : Type} [Field K] (F : Payload.GeometricFamily K)
    (a : α) (root : ∀ m, F.occurs m → chartOccurs c chart Ω a m)
    (h : ∃ n, Derives (readPlans (parseCode (chartCheck one solve chart))) (a,n)) :
    Degree.familyBound F (bound (readPlans (parseCode (chartCheck one solve chart))) a h).val :=
  family_result _ F (chartOccurs c chart Ω)
    (parse_local _ _ (chart_safe c one ho solve correct chart)) a h root

#print axioms chart_result
end Q473Plus.Effect.FiniteProof
