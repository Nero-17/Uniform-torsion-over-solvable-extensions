import AtlasStrat23GenericZero

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Extend19 Payload

theorem baseDenomEval {k Ω β ι : Type} [Field k] [Field Ω] [Algebra k Ω]
    (s : MvPolynomial β k) (a : β → Ω) (x : ι → Ω) :
    MvPolynomial.aeval (Sum.elim a x)
      (MvPolynomial.rename (Sum.inl : β → β ⊕ ι) s) = MvPolynomial.aeval a s := by
  induction s using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,map_mul,hp,MvPolynomial.rename_X,
      MvPolynomial.aeval_X,MvPolynomial.aeval_X]; rfl

theorem tableDenomRestricted {k Ω β ι : Type} [Field k] [Field Ω] [Algebra k Ω]
    (enc : ℕ → k) (G : List (EquationCode (β ⊕ ι)))
    (q : EquationCode (β ⊕ ι)) (s : MvPolynomial β k)
    (code : decodeEquation enc q = MvPolynomial.rename (Sum.inl : β → β ⊕ ι) s)
    (a : β → Ω) (x : ι → Ω)
    (h : MvPolynomial.aeval (Sum.elim a x)
      ((q :: G).map (decodeEquation enc)).prod ≠ 0) :
    MvPolynomial.aeval a s ≠ 0 := by
  rw [List.map_cons,List.prod_cons,map_mul,code,baseDenomEval] at h
  exact left_ne_zero_of_mul h

#print axioms baseDenomEval
#print axioms tableDenomRestricted
end Q473Plus.Effect.FiniteProof.Leaf19
