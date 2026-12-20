import SearchEffective23All
namespace Q473Plus.Effect.Payload
open Atlas

private theorem andComp23 {f g : ℕ → ℕ → Bool} (hf : Computable₂ f) (hg : Computable₂ g) :
    Computable₂ (fun x y => f x y && g x y) := by
  have eq : (fun x y => f x y && g x y) = fun x y => cond (f x y) (g x y) false := by
    funext x y
    cases f x y <;> rfl
  rw [eq]
  unfold Computable₂ at *
  exact Computable.cond hf hg (Computable.const false)

variable {K J : Type} [Field K] [Fintype J] [Encodable K] {l n m r : ℕ}
  (test : Formula K (Fin n) → Bool) (B T : J → FractionPair K n)
  (X : Fin l → FractionPair K n) (G : J → Fin m → FractionPair K n)
  (e b c : ℕ → ℕ → ℕ) (s : ℕ → ℕ → ℕ × (J → ℕ))
  (W : ℕ → ℕ → J → ℕ × (J → ℕ)) (inv : ℕ → ℕ → J → ℕ)
  (U : ∀ x y, Fin l × (J × Fin l) → (Fin (e x y) → Fin (b x y+c x y) → Fin l) → K)
  (num : Fin r ≃ J)

set_option maxHeartbeats 1800000 in
theorem fractionWitness_computable23
    (pos : Computable₂ (fun x y => decide (0 < e x y)))
    (nz : Computable₂ (fun x y => tupleNonzeroTest test B T (-1,e x y)
      (fractionTuple test G (s x y))))
    (coord : Computable₂ (fun x y => ((List.finRange r).map num).all
      (fun j => tupleCoordinateTest test B T (b x y,-1) (fractionTuple test G (W x y j)))))
    (inverse : Computable₂ (fun x y => sectionInverseCheck test
      (fun j => fractionTuple test G (W x y j)) (fun j => chartEnumCode (G j) (inv x y j))))
    (sum : Computable₂ (fun x y => sectionSumCheck test (e x y) (b x y) (c x y) X
      (fractionTuple test G (s x y)).1 (fun j => (fractionTuple test G (W x y j)).1) (U x y))) :
    Computable₂ (fun x y => fractionWitness test B T X G (e x y) (b x y) (c x y)
      (s x y) (W x y) (inv x y) (U x y)) := by
  have eq := funext fun x => funext fun y => fractionWitness_list23 test B T X G
    (e x y) (b x y) (c x y) (s x y) (W x y) (inv x y) (U x y) num
  rw [eq]
  exact andComp23 pos (andComp23 nz (andComp23 coord (andComp23 inverse sum)))

#print axioms fractionWitness_computable23
end Q473Plus.Effect.Payload
