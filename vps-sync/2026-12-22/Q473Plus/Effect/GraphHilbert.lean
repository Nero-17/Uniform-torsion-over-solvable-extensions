import Q473Plus.Effect.SegreGraph
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {r p l n : ℕ}

noncomputable def graphIdeal (c : R → k) (one : R)
    (b : Fin l → Formula (R ⊕ Fin p) (Fin 3 × Fin r))
    (idx : Fin n ≃ TripleIndex r) (x : Fin p → Ω) :=
  vanishingIdeal Ω (segreGraph idx (fun z => holds c (coneQuery one b) (Sum.elim x z)))

theorem graph_hilbert_invariant (c : R → k) (one : R)
    (b : Fin l → Formula (R ⊕ Fin p) (Fin 3 × Fin r))
    (idx : Fin n ≃ TripleIndex r) (x y : Fin p → Ω)
    (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (eq : coneIdeal c b y = Ideal.map (framePull 3 f).toRingHom (coneIdeal c b x))
    (d : ℕ) :
    Module.finrank Ω ↥((graphIdeal c one b idx x).restrictScalars Ω ⊓
      homogeneousSubmodule (Fin 1 × Fin n) Ω d) =
    Module.finrank Ω ↥((graphIdeal c one b idx y).restrictScalars Ω ⊓
      homogeneousSubmodule (Fin 1 × Fin n) Ω d) := by
  have he : graphIdeal c one b idx y = Ideal.map (framePull 1 (segreChange idx f)).toRingHom
      (graphIdeal c one b idx x) :=
    segreGraph_transport idx f (fun z => holds c (coneQuery one b) (Sum.elim x z))
      (fun z => holds c (coneQuery one b) (Sum.elim y z))
      (cone_transform_graphs c one b x y f eq)
  rw [he]
  exact segre_hilbert idx f _ d
end Q473Plus.Effect.Atlas.Query
