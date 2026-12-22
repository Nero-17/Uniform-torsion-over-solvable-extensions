import Q473Plus.Effect.ConeReindex
import Q473Plus.Effect.SegreConeScale
import Q473Plus.Effect.SegreFormula
namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {q p r n t : ℕ}

theorem segre_reindex_scale (c : R → k) (one : R) (idx : Fin n ≃ TripleIndex r)
    (j : Fin q → Fin p)
    (g : Fin t → Formula (R ⊕ Fin q) (Fin 1 × Fin n)) (x : Fin p → Ω)
    (hom : ∀ i, ∃ d, (((g i).recode Formula.coeff
      (fun z => .var z.2)).poly (familyCoeff c (x ∘ j))).IsHomogeneous d) :
    let b := fun i => (segreFormula idx (g i)).recode (Formula.coeff ∘ Sum.map id j) Formula.var
    ∀ (u : Fin 3 → Fin r → Ω) (a : Fin 3 → Ω), (∀ i, a i ≠ 0) →
      (holds c (coneQuery one b) (Sum.elim x (Function.uncurry (fun i => a i • u i))) ↔
       holds c (coneQuery one b) (Sum.elim x (Function.uncurry u))) := by
  intro b u a ha
  have spec (v : Fin 3 → Fin r → Ω) :
      holds c (coneQuery one b) (Sum.elim x (Function.uncurry v)) ↔
      holds c (coneQuery one g) (Sum.elim (x ∘ j) (fun z =>
        segrePoint (v 0) (v 1) (v 2) (idx z.2))) := by
    rw [← segreFormula_spec c one idx g (x ∘ j) v,coneQuery_spec,coneQuery_spec]
    exact Iff.of_eq (congrArg (fun I => Function.uncurry v ∈ MvPolynomial.zeroLocus Ω I)
      (coneIdeal_reindex c j (fun i => segreFormula idx (g i)) x))
  rw [spec,spec]
  exact segre_cone_scale c one idx g (x ∘ j) hom u a ha
end Q473Plus.Effect.Atlas.Query

