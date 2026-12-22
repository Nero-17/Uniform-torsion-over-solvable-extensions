import Q473Plus.Effect.SegreFormula
import Q473Plus.Effect.ConeTransform
import Q473Plus.Effect.ConeDegree
import Q473Plus.Effect.SegreHilbert

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    {r p t n : ℕ}

theorem chartSegrePull (c : R → k) (one : R)
    (g h : Fin t → Formula (R ⊕ Fin p) (Fin 1 × Fin n))
    (idx : Fin n ≃ TripleIndex r) (x y : Fin p → Ω)
    (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (eq : coneIdeal c h y =
      Ideal.map (framePull 1 (segreChange idx f)).toRingHom (coneIdeal c g x)) :
    coneIdeal c (fun i => segreFormula idx (h i)) y =
      Ideal.map (framePull 3 f).toRingHom (coneIdeal c (fun i => segreFormula idx (g i)) x) := by
  let A := coneIdeal c (fun i => segreFormula idx (g i)) x
  let B := coneIdeal c (fun i => segreFormula idx (h i)) y
  have pull {s m : ℕ} (e : (Fin m → Ω) ≃ₗ[Ω] (Fin m → Ω))
      (I : Ideal (MvPolynomial (Fin s × Fin m) Ω)) (z : Fin s × Fin m → Ω) :
      z ∈ zeroLocus Ω (Ideal.map (framePull s e).toRingHom I) ↔
      Function.uncurry (inFrame e z) ∈ zeroLocus Ω I := by
    rw [mem_zeroLocus_iff,mem_zeroLocus_iff]
    change Ideal.map (framePull s e).toRingHom I ≤ RingHom.ker (aeval z).toRingHom ↔ _
    rw [Ideal.map_le_iff_le_comap]
    change (∀ P ∈ I, aeval z (framePull s e P) = 0) ↔ _
    simp only [framePull_eval]
  have tr (u : Fin 3 → Fin r → Ω) :
      Function.uncurry u ∈ zeroLocus Ω B ↔
      Function.uncurry (fun i => f.symm (u i)) ∈ zeroLocus Ω A := by
    have e : (segreChange idx f).symm (segrePoint (u 0) (u 1) (u 2) ∘ idx) =
        segrePoint (f.symm (u 0)) (f.symm (u 1)) (f.symm (u 2)) ∘ idx := by
      apply (segreChange idx f).injective
      rw [LinearEquiv.apply_symm_apply,segreChange_point]
      simp
    unfold B A
    rw [← coneQuery_spec c one,← coneQuery_spec c one,segreFormula_spec,segreFormula_spec,
      coneQuery_spec,coneQuery_spec,eq,pull]
    change (fun j : Fin 1 × Fin n =>
      (segreChange idx f).symm (segrePoint (u 0) (u 1) (u 2) ∘ idx) j.2) ∈
      zeroLocus Ω (coneIdeal c g x) ↔ _
    rw [e]
    rfl
  have loci : zeroLocus Ω B = zeroLocus Ω (Ideal.map (framePull 3 f).toRingHom A) := by
    ext z
    rw [pull]
    exact tr (Function.curry z)
  have rad : (Ideal.map (framePull 3 f).toRingHom A).IsRadical := by
    have sur : Function.Surjective (framePull 3 f).toRingHom :=
      fun P => ⟨framePull 3 f.symm P,framePull_inverse f.symm P⟩
    intro P hP
    obtain ⟨n,hn⟩ := hP
    obtain ⟨Q,rfl⟩ := sur P
    rw [← map_pow,Ideal.mem_map_iff_of_surjective _ sur] at hn
    obtain ⟨U,hU,eu⟩ := hn
    have inj : Function.Injective (framePull 3 f).toRingHom :=
      Function.LeftInverse.injective (show Function.LeftInverse (framePull 3 f.symm)
        (framePull 3 f).toRingHom from framePull_inverse f)
    have hq : Q ^ n ∈ A := (inj eu) ▸ hU
    exact Ideal.mem_map_of_mem _ ((coneIdeal_radical c _ x) (⟨n,hq⟩))
  have E := congrArg (vanishingIdeal Ω) loci
  rw [vanishingIdeal_zeroLocus_eq_radical,vanishingIdeal_zeroLocus_eq_radical,
    rad.radical] at E
  exact (show B.IsRadical from coneIdeal_radical c _ y).radical.symm.trans E
end Q473Plus.Effect.Atlas.Query


