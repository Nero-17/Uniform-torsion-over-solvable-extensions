import Q473Plus.Effect.RootVariable
import Q473Plus.Effect.LiftUnit
namespace Q473Plus.Effect.Atlas.Query

def primitiveTest (N : ℕ) : Query ℕ (Fin 1 ⊕ Empty) :=
  .both (.atom (.zero (.sub (Formula.rootPower (.inl 0) N) (.coeff 0))))
    (eachQuery 0 fun i : Fin (N-1) =>
      .atom (.neg (.zero (.sub (Formula.rootPower (.inl 0) (i.val + 1)) (.coeff 0)))))

theorem primitiveTest_spec {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    (c : ℕ → k) (hc : c 0 = 1) {N : ℕ} (hn : 0 < N) (x : Fin 1 ⊕ Empty → Ω) :
    holds c (primitiveTest N) x ↔ IsPrimitiveRoot (x (.inl 0)) N := by
  rw [primitiveTest,holds,eachQuery_spec]
  simp only [holds,Test.holds,Formula.poly,map_sub,Formula.eval_rootPower c hc,
    hc,map_one,sub_eq_zero]
  constructor
  · rintro ⟨h,hs⟩
    apply IsPrimitiveRoot.mk_of_lt _ hn h
    intro i hi hlt
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact hs ⟨j,by omega⟩
  · intro h
    refine ⟨h.pow_eq_one,?_⟩
    intro i
    exact h.pow_ne_one_of_pos_of_lt (by omega) (by omega)

end Q473Plus.Effect.Atlas.Query
