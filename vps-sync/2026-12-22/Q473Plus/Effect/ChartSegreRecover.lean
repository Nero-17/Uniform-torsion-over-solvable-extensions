import Q473Plus.Effect.GraphHilbert
import Q473Plus.Effect.SegreFormula

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    {r p t n : ℕ}

theorem chartSegreRecover (c : R → k) (one : R)
    (g : Fin t → Formula (R ⊕ Fin p) (Fin 1 × Fin n))
    (idx : Fin n ≃ TripleIndex r) (x : Fin p → Ω)
    (split : ∀ z ∈ zeroLocus Ω (coneIdeal c g x),
      ∃ u v w : Fin r → Ω, z = fun j => segrePoint u v w (idx j.2)) :
    coneIdeal c g x = graphIdeal c one (fun i => segreFormula idx (g i)) idx x := by
  have test (u v w : Fin r → Ω) :
      holds c (coneQuery one (fun i => segreFormula idx (g i)))
        (Sum.elim x (triple u v w)) ↔
      (fun j : Fin 1 × Fin n => segrePoint u v w (idx j.2)) ∈
        zeroLocus Ω (coneIdeal c g x) := by
    rw [← coneQuery_spec c one]
    exact segreFormula_spec c one idx g x (Function.curry (triple u v w))
  have loci : zeroLocus Ω (coneIdeal c g x) =
      segreGraph idx (fun z => holds c (coneQuery one (fun i => segreFormula idx (g i)))
        (Sum.elim x z)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨u,v,w,rfl⟩ := split z hz
      exact ⟨u,v,w,(test u v w).mpr hz,rfl⟩
    · rintro ⟨u,v,w,h,rfl⟩
      exact (test u v w).mp h
  have e := congrArg (vanishingIdeal Ω) loci
  rw [vanishingIdeal_zeroLocus_eq_radical, (coneIdeal_radical c g x).radical] at e
  exact e

end Q473Plus.Effect.Atlas.Query

