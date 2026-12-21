import SearchLeaf19Ideal

namespace Q473Plus.Effect.FiniteProof.Leaf19
variable {K Ω B I : Type} [Field K] [Field Ω] [Algebra K Ω]

def onTable68 (y : B → Ω) (x : I → Ω) (L G : List (MvPolynomial (B ⊕ I) K)) : Prop :=
  (∀ p ∈ L, MvPolynomial.aeval (Sum.elim y x) p = 0) ∧
    MvPolynomial.aeval (Sum.elim y x) G.prod ≠ 0

theorem samePointPartition68 (y : B → Ω) (x : I → Ω)
    (L G : List (MvPolynomial (B ⊕ I) K)) (b q : MvPolynomial (B ⊕ I) K) :
    (onTable68 y x L G ↔ onTable68 y x (q :: b :: L) G ∨
      onTable68 y x (b :: L) (q :: G) ∨ onTable68 y x L (b :: G)) ∧
    ¬ (onTable68 y x (q :: b :: L) G ∧ onTable68 y x (b :: L) (q :: G)) ∧
    ¬ (onTable68 y x (q :: b :: L) G ∧ onTable68 y x L (b :: G)) ∧
    ¬ (onTable68 y x (b :: L) (q :: G) ∧ onTable68 y x L (b :: G)) := by
  classical
  simp only [onTable68, List.forall_mem_cons, List.prod_cons, map_mul, mul_ne_zero_iff]
  tauto

theorem readSamePoint68 (y : B → Ω) (x : I → Ω)
    (L G : List (MvPolynomial (B ⊕ I) K)) (b q : MvPolynomial (B ⊕ I) K)
    (readPoint : (B → Ω) → (I → Ω) → Prop)
    (closed : onTable68 y x (q :: b :: L) G → readPoint y x)
    (inside : onTable68 y x (b :: L) (q :: G) → readPoint y x)
    (outside : onTable68 y x L (b :: G) → readPoint y x)
    (h : onTable68 y x L G) : readPoint y x := by
  rcases (samePointPartition68 y x L G b q).1.mp h with hc | hi | ho
  · exact closed hc
  · exact inside hi
  · exact outside ho

#print axioms samePointPartition68
#print axioms readSamePoint68
end Q473Plus.Effect.FiniteProof.Leaf19
