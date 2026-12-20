import SearchExtend19Tagged

namespace Q473Plus.Effect.FiniteProof.Extend19
variable {α ι : Type} (F : α → Type) [∀ a, Field (F a)]
  (eqs neq : ∀ a, List (MvPolynomial ι (F a)))
  (a b : α) [Algebra (F a) (F b)]
  [DecidableEq (List (MvPolynomial ι (F b)))]

noncomputable def checkLists : Bool :=
  decide (eqs b = (eqs a).map (MvPolynomial.map (algebraMap (F a) (F b))) ∧
    neq b = (neq a).map (MvPolynomial.map (algebraMap (F a) (F b))))

theorem exactCheck :
    checkLists F eqs neq a b = true ↔
      eqs b = (eqs a).map (MvPolynomial.map (algebraMap (F a) (F b))) ∧
      neq b = (neq a).map (MvPolynomial.map (algebraMap (F a) (F b))) :=
  decide_eq_true_iff

theorem checkedExtension [FiniteDimensional (F a) (F b)]
    (ok : checkLists F eqs neq a b = true) (n : ℕ)
    (h : tagged F eqs neq a n) :
    sampleCheck (tagged F eqs neq) n (.extend b) := by
  obtain ⟨he,hn⟩ := (exactCheck F eqs neq a b).mp ok
  exact fixedExtension F eqs neq a b he hn n h

#print axioms checkedExtension
end Q473Plus.Effect.FiniteProof.Extend19
