import SearchEffective23All
namespace Q473Plus.Effect.Payload
open Atlas

theorem fixedListAll_computable23 {J : Type} (p : ℕ → ℕ → J → Bool)
    (hp : ∀ j, Computable₂ (fun x y => p x y j)) (js : List J) :
    Computable₂ (fun x y => js.all (p x y)) := by
  induction js with
  | nil => exact Computable.const true
  | cons j js ih =>
    have eq : (fun x y => (j :: js).all (p x y)) =
        fun x y => cond (p x y j) (js.all (p x y)) false := by
      funext x y
      rw [List.all_cons]
      cases p x y j <;> rfl
    rw [eq]
    exact Computable.cond (hp j) ih (Computable.const false)

variable {K J : Type} [Field K] [Fintype J] [Encodable K] {n m r : ℕ}
  (test : Formula K (Fin n) → Bool) (G : J → Fin m → FractionPair K n)
  (W : ℕ → ℕ → J → ℕ × (J → ℕ)) (inv : ℕ → ℕ → J → ℕ)
  (num : Fin r ≃ J)

set_option maxHeartbeats 1200000 in
theorem inverseLocal_computable23
    (check : ∀ i : Fin r, Computable₂ (fun x y => fractionTest test
      (FractionPair.mul ((fractionTuple test G (W x y (num i))).2 (num i))
        (chartEnumCode (G (num i)) (inv x y (num i)))) (FractionPair.coeff (1 : K)))) :
    Computable₂ (fun x y => sectionInverseCheck test
      (fun j => fractionTuple test G (W x y j)) (fun j => chartEnumCode (G j) (inv x y j))) := by
  let p := fun x y j => fractionTest test
    (FractionPair.mul ((fractionTuple test G (W x y j)).2 j)
      (chartEnumCode (G j) (inv x y j))) (FractionPair.coeff (1 : K))
  have each : ∀ j, Computable₂ (fun x y => p x y j) := by
    intro j
    obtain ⟨i,rfl⟩ := num.surjective j
    exact check i
  have eq : (fun x y => sectionInverseCheck test
      (fun j => fractionTuple test G (W x y j)) (fun j => chartEnumCode (G j) (inv x y j))) =
      fun x y => ((List.finRange r).map num).all (p x y) := by
    funext x y
    apply Bool.eq_iff_iff.mpr
    rw [sectionInverseCheck, decide_eq_true_eq, numberedAll23]
  rw [eq]
  exact fixedListAll_computable23 p each _

#print axioms inverseLocal_computable23
end Q473Plus.Effect.Payload
