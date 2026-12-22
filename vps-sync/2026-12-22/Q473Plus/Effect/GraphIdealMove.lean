import Q473Plus.Effect.GraphHilbert

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    {r p l n : ℕ}

noncomputable def movedGraphIdeal (c : R → k) (one : R)
    (b : Fin l → Formula (R ⊕ Fin p) (Fin 3 × Fin r))
    (idx : Fin n ≃ TripleIndex r) (x : Fin p → Ω)
    (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) :=
  vanishingIdeal Ω (segreGraph idx (fun z =>
    z ∈ zeroLocus Ω (Ideal.map (framePull 3 f).toRingHom (coneIdeal c b x))))

theorem movedGraphIdeal_eq (c : R → k) (one : R)
    (b : Fin l → Formula (R ⊕ Fin p) (Fin 3 × Fin r))
    (idx : Fin n ≃ TripleIndex r) (x : Fin p → Ω)
    (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) :
    movedGraphIdeal c one b idx x f =
      Ideal.map (framePull 1 (segreChange idx f)).toRingHom (graphIdeal c one b idx x) := by
  unfold movedGraphIdeal graphIdeal
  apply segreGraph_transport idx f
  intro u v w
  have h : Function.uncurry (inFrame f (triple (f u) (f v) (f w))) = triple u v w := by
    funext j
    obtain ⟨i,j⟩ := j
    fin_cases i
    · change f.symm (f u) j = u j
      rw [f.symm_apply_apply]
    · change f.symm (f v) j = v j
      rw [f.symm_apply_apply]
    · change f.symm (f w) j = w j
      rw [f.symm_apply_apply]
  rw [coneQuery_spec, mem_zeroLocus_iff, mem_zeroLocus_iff]
  change Ideal.map (framePull 3 f).toRingHom (coneIdeal c b x) ≤
    RingHom.ker (aeval (triple (f u) (f v) (f w))).toRingHom ↔ _
  rw [Ideal.map_le_iff_le_comap]
  change (∀ P ∈ coneIdeal c b x,
    aeval (triple (f u) (f v) (f w)) (framePull 3 f P) = 0) ↔ _
  simp only [framePull_eval,h]

end Q473Plus.Effect.Atlas.Query

