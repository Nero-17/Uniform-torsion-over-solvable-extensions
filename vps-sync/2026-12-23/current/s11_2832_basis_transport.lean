import s11_2832_cond_select_rebuild
import s11_2832_ray_transport_rebuild

namespace Q473.BasisTransport2832
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
open Q473.Dominant2832 Q473.CondSelectRebuild2832
open BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting
open Q473.RayPrimeRebuild2832 (genericVariety genericIdeal genericIdeal_homogeneous_iff)
open Q473.RayTransportRebuild2832 (ratio_mem transport)
open Q473.RayTransportRebuild2832.ProjVariety (coord functionField FracField)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6000
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Q473.RayPrimeRebuild2832.ProjVariety.isPrime

variable {k : Type} [Field k] [CharZero k] {r : ℕ}
  {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]

theorem basis_transport (π : X ⟶ Spec (CommRingCat.of k)) [Smooth π]
    (D : X.Modules) (hD : fixedCanonical π D) (n m : ℕ) (hm : 0 < m)
    (dim : topologicalKrullDim X = n)
    (p : Y ⟶ Spec (CommRingCat.of k)) (g : Y ⟶ projective (Fin (r+1)))
    [IsClosedImmersion (prod.lift p g)] (ydim : topologicalKrullDim Y = n) :
    let M := linePower D m
    letI := globalScalars π M
    letI := scalars π
    letI := scalars p
    ∀ (b : Module.Basis (Fin (r+1)) k Γ(M,⊤)) (j : Fin (r+1)) (l : live g), l.val = j →
    ∀ E : Y.functionField →ₐ[k] X.functionField,
      (∀ i, genericValue M (b i) = E (genericRatios g l i) • genericValue M (b j)) →
      let V := genericVariety p g l
      let R : Fin (r+1) → functionField V :=
        fun i => ⟨coord V i / coord V l.val, ratio_mem p g l i⟩
      ∃ e : functionField V ≃ₐ[k] Y.functionField,
        let F := E.comp e.toAlgHom
        F.fieldRange = E.fieldRange ∧
        topologicalKrullDim Y = n ∧ Algebra.trdeg k (functionField V) = n ∧
        Algebra.trdeg k Y.functionField = n ∧
        (∀ t, MvPolynomial.X t ∉ V.ideal) ∧
        (∀ i, e (R i) = genericRatios g l i) ∧
        (∀ i t, ((R i / R t : functionField V) : FracField V) = coord V i / coord V t ∧
          F (R i / R t) ≠ 0 ∧
          F (R i / R t) • genericValue M (b t) = genericValue M (b i)) ∧
        ∃ (a : Fin n → Fin (r+1)) (s : Fin (n+1) → Γ(M,⊤))
          (c : stalkSpace M (genericPoint X) ≃ₗ[X.functionField] PluriForm k X.functionField n m)
          (ω : Fin (n+1) → PluriForm k X.functionField n m),
          l.val = j ∧ s 0 = b j ∧ (∀ i : Fin n, s i.succ = b (a i)) ∧
          c (genericValue M (b j)) ≠ 0 ∧ ω 0 ≠ 0 ∧
          AlgebraicIndependent k (fun i => F (R (a i))) ∧
          (∀ t, ω t = c (genericValue M (s t))) ∧
          ω 0 = c (genericValue M (b j)) ∧
          (∀ i : Fin n, ω i.succ = c (genericValue M (b (a i)))) ∧
          (∀ i : Fin n, F (R (a i)) • ω 0 = ω i.succ) ∧
          IndependentRatios k n m ω := by
  classical
  intro M
  letI := globalScalars π M
  letI := scalars π
  letI := scalars p
  intro b j l hj E hE V R
  letI : LocallyOfFiniteType p := image_finite_type p g
  have ht := Q473.RayTransportRebuild2832.transport p g l
  rw [scalar_agreement p] at ht
  obtain ⟨e,he,d,hd,hv,hy⟩ := ht
  have hdn : d = n := by exact_mod_cast hd.symm.trans ydim
  subst d
  let F := E.comp e.toAlgHom
  have hF (i : Fin (r+1)) : F (R i) = E (genericRatios g l i) :=
    congrArg E (he i)
  have hc : comparisonAt D n m (baseField π) :=
    GeoFiber2832.compare_fixed π D hD n m dim
  have hc' : comparisonAt D n m (scalars π) :=
    (congrArg (comparisonAt (k := k) D n m) (scalar_agreement π)).mp hc
  obtain ⟨c₀,hc₀⟩ := hc'
  have nz (i : Fin (r+1)) : E (genericRatios g l i) ≠ 0 := by
    intro h
    apply hc₀ (b i) (b.ne_zero i)
    rw [hE i, h, zero_smul, map_zero]
  have hn (i : Fin (r+1)) : F (R i) ≠ 0 := by
    rw [hF i]
    exact nz i
  have outside (t : Fin (r+1)) : MvPolynomial.X t ∉ V.ideal := by
    intro h
    have eq := (genericIdeal_homogeneous_iff p g l
      (MvPolynomial.isHomogeneous_X (R := k) t)).mp h
    rw [scalar_agreement p, MvPolynomial.aeval_X] at eq
    exact nz t (by rw [eq, map_zero])
  have pivot : coord V l.val ≠ 0 := by
    intro h
    have h0 : R l.val = 0 := by
      apply Subtype.ext
      change coord V l.val / coord V l.val = 0
      rw [h, zero_div]
    exact hn l.val (by rw [h0, map_zero])
  refine ⟨e, ?_, ydim, hv, hy, outside, he, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨e z,rfl⟩
    · rintro ⟨z,rfl⟩
      exact ⟨e.symm z, congrArg E (e.apply_symm_apply z)⟩
  · intro i t
    refine ⟨div_div_div_cancel_right₀ pivot (coord V i) (coord V t), ?_, ?_⟩
    · change F (R i / R t) ≠ 0
      rw [map_div₀]
      exact div_ne_zero (hn i) (hn t)
    · change F (R i / R t) • genericValue M (b t) = genericValue M (b i)
      rw [map_div₀, hF i, hF t, hE t, hE i, smul_smul, div_mul_cancel₀ _ (nz t)]
  · obtain ⟨a,s,c,ω,hl,hs,ht',h0,ha,hw,hw0,hws,hmul,hir⟩ :=
      select_same π D hD n m hm dim p g ydim b j l hj E hE
    refine ⟨a,s,c,ω,hl,hs,ht',h0,?_,?_,hw,hw0,hws,?_,hir⟩
    · rw [hw0]
      exact h0
    · change AlgebraicIndependent k (fun i => F (R (a i)))
      simp only [hF]
      exact ha
    · intro i
      change F (R (a i)) • ω 0 = ω i.succ
      rw [hF]
      exact (hmul i).symm

#print axioms basis_transport
end
end Q473.BasisTransport2832
