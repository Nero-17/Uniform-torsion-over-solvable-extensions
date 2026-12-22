import Q473Plus.Effect.FrameMove
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    {r p l t : ℕ}

noncomputable def framePull (t : ℕ) (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) :
    MvPolynomial (Fin t × Fin r) Ω →ₐ[Ω] MvPolynomial (Fin t × Fin r) Ω :=
  aeval fun i => ∑ j : Fin r, C (f.symm (Pi.single j 1) i.2) * X (i.1,j)

theorem framePull_eval (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (z : Fin t × Fin r → Ω) (P : MvPolynomial (Fin t × Fin r) Ω) :
    aeval z (framePull t f P) = aeval (Function.uncurry (inFrame f z)) P := by
  classical
  have e : (aeval z).comp (framePull t f) = aeval (Function.uncurry (inFrame f z)) := by
    ext i
    simp only [AlgHom.comp_apply,framePull,aeval_X,map_sum,map_mul,aeval_C,
      Function.uncurry,inFrame]
    have h : (∑ j : Fin r, z (i.1,j) • (Pi.single j 1 : Fin r → Ω)) =
        (fun j => z (i.1,j)) := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    rw [← h,map_sum,Finset.sum_apply]
    simp [mul_comm]
  exact DFunLike.congr_fun e P

theorem cone_transform (c : R → k) (one : R)
    (a : Fin l → Formula (R ⊕ Fin p) (Fin t × Fin r))
    (x y : Fin p → Ω) (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (eq : coneIdeal c a y = Ideal.map (framePull t f).toRingHom (coneIdeal c a x))
    (z : Fin t × Fin r → Ω) :
    holds c (coneQuery one a) (Sum.elim y z) ↔
      holds c (coneQuery one a) (Sum.elim x (Function.uncurry (inFrame f z))) := by
  rw [coneQuery_spec,coneQuery_spec,eq,mem_zeroLocus_iff,mem_zeroLocus_iff]
  change Ideal.map (framePull t f).toRingHom (coneIdeal c a x) ≤
    RingHom.ker (aeval z).toRingHom ↔ _
  rw [Ideal.map_le_iff_le_comap]
  change (∀ P ∈ coneIdeal c a x, aeval z (framePull t f P) = 0) ↔ _
  simp only [framePull_eval]
end Q473Plus.Effect.Atlas.Query

