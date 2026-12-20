import Q473Plus.Cad.DenseEvaluation
open Set PrimeSpectrum
namespace Q473Plus.Cad
variable {S R Ω : Type} [TopologicalSpace S] [CommRing R] [Field Ω]

def evaluationSpectrum (f : S → R →+* Ω) (s : S) : PrimeSpectrum R :=
  ⟨RingHom.ker (f s), RingHom.ker_isPrime _⟩

theorem evaluation_closed (f : S → R →+* Ω) (hc : Continuous (evaluationSpectrum f)) (r : R) :
    IsClosed {s | f s r = 0} := by
  have he : {s | f s r = 0} = evaluationSpectrum f ⁻¹' zeroLocus {r} := by
    ext s
    rw [mem_preimage,mem_zeroLocus,singleton_subset_iff]
    exact RingHom.mem_ker.symm
  rw [he]
  exact (isClosed_zeroLocus _).preimage hc

omit [TopologicalSpace S] in
theorem evaluation_reduced [IsReduced R] (f : S → R →+* Ω)
    (hd : DenseRange (evaluationSpectrum f)) (r : R) (h : ∀ s, f s r = 0) :
    r = 0 := by
  have hz : zeroLocus ({r} : Set R) = univ := by
    apply eq_univ_of_forall
    intro x
    refine hd.induction_on (p := fun y => y ∈ zeroLocus {r}) x (isClosed_zeroLocus _) ?_
    intro s
    rw [mem_zeroLocus,singleton_subset_iff]
    exact RingHom.mem_ker.mpr (h s)
  have hr : r ∈ nilradical R := (zeroLocus_eq_univ_iff _).mp hz (mem_singleton r)
  rw [nilradical_eq_zero] at hr
  exact hr

def DenseEvaluation.ofSpectrum {Γ k X : Type} [Group Γ] [Field k] [Algebra k Ω]
    {pt : X → S} {F : IntermediateField k Ω} {τ : (Ω ≃ₐ[F] Ω) →* Γ}
    [IsReduced R] {K A L G ι : Type} [Field K] [CharZero K] [Algebra R K]
    [CommRing A] [Algebra R A] [Algebra.FiniteType R A] [Module.Flat R K]
    (f : S → R →+* Ω) (g : X → A →+* Ω)
    (compatible : ∀ x r, g x (algebraMap R A r) = f (pt x) r)
    (hc : Continuous (evaluationSpectrum f)) (hd : DenseRange (evaluationSpectrum f))
    [Field L] [Algebra K L] [IsAlgClosed L] [IsGalois K L] [Group G] [MulAction G ι]
    (ρ : (L ≃ₐ[K] L) →* Γ) (surj : Function.Surjective ρ)
    (B : StalkAction G Γ ι) (σ : (Ω ≃ₐ[k] Ω) →* G)
    (e : (F →ₐ[k] Ω) ≃ ι)
    (equivariance : ∀ g : Ω ≃ₐ[k] Ω, e (g.toAlgHom.comp F.val) = σ g • e F.val)
    (comparison : ∀ g : Ω ≃ₐ[F] Ω, B.act (σ (g.restrictScalars k)) (e F.val) = τ g)
    [σ.range.FiniteIndex]
    (functorial : ∀ (E : IntermediateField K L) [FiniteDimensional K E]
      (q : A →+* E), (∀ r, q (algebraMap R A r) = algebraMap K E (algebraMap R K r)) →
      ∃ lift : E.fixingSubgroup →* MulAction.stabilizer G (e F.val),
        ∀ h : E.fixingSubgroup, B.onBlock (e F.val) (lift h) = ρ h) :
    DenseEvaluation pt F τ :=
  .mk R K A L G ι f g compatible (evaluation_closed f hc) (evaluation_reduced f hd)
    ρ surj B σ e equivariance comparison functorial
end Q473Plus.Cad
