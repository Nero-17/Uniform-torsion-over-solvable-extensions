import SearchEffective23All
namespace Q473Plus.Effect.Payload
open Atlas FractionPair SearchEffective23Min
variable {K J : Type} [Field K] [Fintype J] {l n r : ℕ}
  (test : Formula K (Fin n) → Bool)
  (e b c : ℕ → ℕ → ℕ) (X : Fin l → FractionPair K n)
  (z : ℕ → ℕ → FractionPair K n) (Y : ℕ → ℕ → J → FractionPair K n)
  (U : ∀ x y, Fin l × (J × Fin l) → (Fin (e x y) → Fin (b x y+c x y) → Fin l) → K)

def sectionSumAt23 (x y : ℕ) (t : Fin l × (J × Fin l)) : Bool :=
  fractionTest test
    (sumCode fun w => FractionPair.mul (FractionPair.coeff (U x y t w))
      (prodCode fun k => prodCode fun u => X (w k u)))
    (FractionPair.mul (z x y) (FractionPair.mul (X t.1)
      (FractionPair.pow (FractionPair.mul (Y x y t.2.1) (FractionPair.pow (X t.2.2) (c x y))) (e x y))))

set_option maxHeartbeats 1500000 in
theorem sectionSumIndexed23
    (num : Fin r ≃ Fin l × (J × Fin l))
    (code : ℕ × ℕ → ℕ) (hc : Computable code)
    (check : ℕ → ℕ → Bool) (hp : Computable₂ check)
    (same : ∀ x y (i : Fin r), check (code (x,y)) i.val =
      sectionSumAt23 test e b c X z Y U x y (num i)) :
    Computable₂ (fun x y => sectionSumCheck test (e x y) (b x y) (c x y) X
      (z x y) (Y x y) (U x y)) := by
  have eq : (fun x y => sectionSumCheck test (e x y) (b x y) (c x y) X
      (z x y) (Y x y) (U x y)) = fun x y => prefixAll23 check (code (x,y)) r := by
    funext x y
    apply Bool.eq_iff_iff.mpr
    rw [sectionSumCheck, decide_eq_true_eq, prefixAll23_spec]
    constructor
    · intro h i hi
      refine (same x y ⟨i,hi⟩).trans ?_
      rcases num ⟨i,hi⟩ with ⟨a,j,q⟩
      exact h a j q
    · intro h a j q
      obtain ⟨i,hi⟩ := num.surjective (a,j,q)
      have t := (same x y i).symm.trans (h i.val i.isLt)
      rw [hi] at t
      exact t
  rw [eq]
  exact (prefixAll23_computable hp).comp hc (Computable.const r)

#print axioms sectionSumIndexed23
end Q473Plus.Effect.Payload
