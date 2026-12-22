import Mathlib

namespace Q473Plus.Effect.Degree

theorem product_ratios {k K I : Type} [Field k] [Field K] [Algebra k K]
    (F : I → IntermediateField k K) (n : I → ℕ) (z : ∀ i, Fin (n i) → F i)
    (hz : ∀ i, IsTranscendenceBasis k (z i)) (hF : iSup F = ⊤) :
    Algebra.IsAlgebraic (IntermediateField.adjoin k
      (Set.range fun p : Σ i, Fin (n i) => (z p.1 p.2 : K))) K := by
  let E := IntermediateField.adjoin k (Set.range fun p : Σ i, Fin (n i) => (z p.1 p.2 : K))
  have htop : (⊤ : IntermediateField k K) ≤ (algebraicClosure E K).restrictScalars k := by
    rw [← hF]
    apply iSup_le
    intro i
    let B := E.comap (F i).val
    have alg : Algebra.IsAlgebraic B (F i) := by
      apply (hz i).isAlgebraic_iff.mpr
      intro j
      have hj : z i j ∈ B := by
        change (z i j : K) ∈ E
        exact IntermediateField.subset_adjoin k _ ⟨⟨i,j⟩,rfl⟩
      exact isAlgebraic_algebraMap (⟨z i j,hj⟩ : B)
    let inclusion : B →+* E :=
      { toFun := fun x => ⟨(x.val : K), x.property⟩
        map_zero' := rfl
        map_one' := rfl
        map_add' := fun _ _ => rfl
        map_mul' := fun _ _ => rfl }
    intro x hx
    change x ∈ algebraicClosure E K
    apply mem_algebraicClosure_iff.mpr
    exact IsAlgebraic.ringHom_of_comp_eq inclusion (algebraMap (F i) K)
      (alg.1 (⟨x,hx⟩ : F i)) inclusion.injective (RingHom.ext fun _ => rfl)
  refine ⟨fun x => ?_⟩
  change IsAlgebraic E x
  apply mem_algebraicClosure_iff.mp
  exact htop (show x ∈ (⊤ : IntermediateField k K) from trivial)

end Q473Plus.Effect.Degree

