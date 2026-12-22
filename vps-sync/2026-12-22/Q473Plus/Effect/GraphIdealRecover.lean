import Q473Plus.Effect.GraphHilbert

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    {r p l n : ℕ}

theorem graphIdeal_of_coneIdeal_eq (c : R → k) (one : R)
    (b : Fin l → Formula (R ⊕ Fin p) (Fin 3 × Fin r))
    (idx : Fin n ≃ TripleIndex r) (x y : Fin p → Ω)
    (h : coneIdeal c b x = coneIdeal c b y) :
    graphIdeal c one b idx x = graphIdeal c one b idx y := by
  have e : (fun z : Fin 3 × Fin r → Ω => holds c (coneQuery one b) (Sum.elim x z)) =
      (fun z => holds c (coneQuery one b) (Sum.elim y z)) := by
    funext z
    exact propext ((coneQuery_spec c one b x z).trans
      ((by rw [h] : z ∈ zeroLocus Ω (coneIdeal c b x) ↔
        z ∈ zeroLocus Ω (coneIdeal c b y)).trans (coneQuery_spec c one b y z).symm))
  unfold graphIdeal
  rw [e]

end Q473Plus.Effect.Atlas.Query

