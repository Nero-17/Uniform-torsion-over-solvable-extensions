import Q473Plus.Effect.PresentationPositive
import Q473Plus.Effect.CheckOrbit

namespace Q473Plus.Effect.Atlas
open MvPolynomial

variable {R I k l Ω : Type} [Field k] [Field l] [Field Ω] [Algebra k Ω] [Algebra l Ω]
    (c : R → k) (d : R → l)

theorem Query.holds_common_field (agree : ∀ r, algebraMap k Ω (c r) = algebraMap l Ω (d r))
    (q : Query R I) (x : I → Ω) : Query.holds c q x ↔ Query.holds d q x := by
  induction q with
  | atom t =>
    simp only [Query.holds]
    induction t with
    | zero p =>
      have eq : aeval x (p.poly c) = aeval x (p.poly d) := by
        induction p <;> simp_all [Formula.poly, aeval_C]
      simp only [Test.holds, eq]
    | neg _ h => exact not_congr h
    | conj _ _ ha hb => exact and_congr ha hb
    | disj _ _ ha hb => exact or_congr ha hb
  | imp _ _ ha hb => exact imp_congr (ha x) (hb x)
  | both _ _ ha hb => exact and_congr (ha x) (hb x)
  | all _ _ h => exact forall_congr' fun y => h (Sum.elim y x)
  | some _ _ h => exact exists_congr fun y => h (Sum.elim y x)

theorem Query.checkOrbit_common_field {p : ℕ}
    (agree : ∀ r, algebraMap k Ω (c r) = algebraMap l Ω (d r))
    (first second : Query R Empty → Bool)
    (hf : ∀ q, first q = true ↔ Query.holds c q (Empty.elim : Empty → Ω))
    (hs : ∀ q, second q = true ↔ Query.holds d q (Empty.elim : Empty → Ω))
    (one : R) (valid : Query R (Fin p)) (orbit : Query R (Fin p ⊕ Fin p))
    (D : PresentationCode R p) :
    Query.checkOrbit first one valid orbit D = true ↔
      Query.checkOrbit second one valid orbit D = true := by
  unfold Query.checkOrbit
  exact (hf _).trans ((Query.holds_common_field c d agree _ _).trans (hs _).symm)

end Q473Plus.Effect.Atlas

