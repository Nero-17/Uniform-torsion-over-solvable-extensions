import K06
import SearchChart

namespace Q473Plus.Effect.FiniteProof
open Atlas Atlas.Query Machine

theorem split_chart_family_L06 {R k Ω α K : Type} [Field k] [Field Ω]
    [Algebra k Ω] [Field K] [Encodable α] [DecidableEq α] {p r : ℕ}
    (c : R → k) (one : R) (ho : c one = 1)
    (solve : Query R Empty → Bool)
    (correct : ∀ q, solve q = true ↔ holds c q (Empty.elim : Empty → Ω))
    (chart : α → Query R (Fin r ⊕ Fin p)) (label : List α → α) (xs : List α)
    (cover : ∀ (pre : List α) (a : α) (tail : List α), xs = pre ++ a :: tail →
      ∀ (x : Fin p → Ω) (v : Fin r → Ω),
        holds c (chart (label (a :: tail))) (Sum.elim v x) →
        holds c (chart a) (Sum.elim v x) ∨ holds c (chart (label tail)) (Sum.elim v x))
    (leaves : ∀ a ∈ xs, ∃ n,
      Derives (readPlans (parseCode (chartCheck one solve chart))) (a,n))
    (empty : ∀ (x : Fin p → Ω) (v : Fin r → Ω),
      ¬ holds c (chart (label [])) (Sum.elim v x))
    (F : Payload.GeometricFamily K)
    (root : ∀ m, F.occurs m → chartOccurs c chart Ω (label xs) m) :
    ∃ M : ℕ, ∀ m, F.occurs m → m ≤ M := by
  have ok : split19Labels label
      (fun b a d => chartCheck one solve chart b (.split a d) 0) xs = true := by
    apply (split19Labels_spec _ _ _).2
    intro pre a tail eq
    exact (correct _).2 ((splitQuery_spec c one ho _ _ _).2 (cover pre a tail eq))
  have nilTree : ∃ n, Derives (readPlans (parseCode (chartCheck one solve chart)))
      (label [],n) := by
    refine emit_code (chartCheck one solve chart) (label []) (.leaf 0) 0 ?_
      (by simp [plans, Machine.support])
    apply fibreLeaf_complete c one ho solve correct (chart (label [])) 0
    intro x
    letI : IsEmpty {v : Fin r → Ω // holds c (chart (label [])) (Sum.elim v x)} :=
      ⟨fun v => empty x v.val v.property⟩
    exact ⟨inferInstance, by simp⟩
  have boundRoot := split19_checked_bound_K06 (chartCheck one solve chart) label
    (fun _ _ _ => 0) xs ok leaves nilTree (chartOccurs c chart Ω)
    (parse_local _ _ (chart_safe c one ho solve correct chart))
  exact ⟨_, fun m hm => boundRoot m (root m hm)⟩

end Q473Plus.Effect.FiniteProof
