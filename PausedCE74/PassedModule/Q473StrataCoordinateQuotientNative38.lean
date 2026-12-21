import Q473StrataStandardRankNative33
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial
noncomputable section

def initialSpanNative38 {σ ι : Type*} (K : Type*) [Field K] (m : ι → σ →₀ ℕ) :
    Ideal (MvPolynomial σ K) :=
  Ideal.span (Set.range fun i => ∏ x ∈ (m i).support, (X x : MvPolynomial σ K) ^ (m i x))

theorem primeAvoidNative38 {K σ ι : Type*} [Field K] [Fintype σ]
    (m : ι → σ →₀ ℕ) (P : Ideal (MvPolynomial σ K)) [P.IsPrime]
    (sub : initialSpanNative38 K m ≤ P) :
    ∃ S : Finset σ, (∀ x, x ∈ S ↔ (X x : MvPolynomial σ K) ∉ P) ∧
      (∀ i, ¬ (m i).support ⊆ S) ∧ (S.card : WithBot ℕ) ≤ standardRankNative33 m := by
  classical
  let S := Finset.univ.filter (fun x : σ => (X x : MvPolynomial σ K) ∉ P)
  have mem : ∀ x, x ∈ S ↔ (X x : MvPolynomial σ K) ∉ P := by
    intro x
    simp [S]
  have avoid : ∀ i, ¬ (m i).support ⊆ S := by
    intro i hi
    have h : (∏ x ∈ (m i).support, (X x : MvPolynomial σ K) ^ (m i x)) ∈ P.primeCompl := by
      apply Submonoid.prod_mem
      intro x hx
      exact P.primeCompl.pow_mem ((mem x).mp (hi hx)) _
    exact h (sub (Ideal.subset_span ⟨i,rfl⟩))
  refine ⟨S,mem,avoid,?_⟩
  unfold standardRankNative33
  exact Finset.le_sup (f := fun T : Finset σ => (T.card : WithBot ℕ))
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S),avoid⟩)

def coordinateProjectionNative38 {σ : Type*} (K : Type*) [Field K]
    (S : Finset σ) : MvPolynomial σ K →ₐ[K] MvPolynomial ↥S K := by
  classical
  exact aeval (fun i => if h : i ∈ S then X ⟨i,h⟩ else 0)

theorem coordinateQuotientNative38 {σ ι : Type*} (K : Type*) [Field K]
    (m : ι → σ →₀ ℕ) (S : Finset σ) (avoid : ∀ i, ¬ (m i).support ⊆ S) :
    ∃ f : (MvPolynomial σ K ⧸ initialSpanNative38 K m) →+* MvPolynomial ↥S K,
      Function.Surjective f ∧ ∀ p : MvPolynomial ↥S K,
        f (Ideal.Quotient.mk (initialSpanNative38 K m) (rename Subtype.val p)) = p := by
  classical
  let g := coordinateProjectionNative38 K S
  have eq : g.comp (rename (Subtype.val : ↥S → σ)) = AlgHom.id K (MvPolynomial ↥S K) := by
    ext i
    simp [g,coordinateProjectionNative38,i.property]
  have sub : initialSpanNative38 K m ≤ RingHom.ker g.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨x,hx,hs⟩ := Finset.not_subset.mp (avoid i)
    have hn : m i x ≠ 0 := Finsupp.mem_support_iff.mp hx
    change g.toRingHom (∏ y ∈ (m i).support, (X y : MvPolynomial σ K) ^ (m i y)) = 0
    rw [map_prod]
    apply Finset.prod_eq_zero hx
    rw [map_pow]
    have zero : g.toRingHom (X x) = 0 := by
      change g (X x) = 0
      simp [g,coordinateProjectionNative38,hs]
    rw [zero,zero_pow hn]
  let f := Ideal.Quotient.lift (initialSpanNative38 K m) g.toRingHom (fun _ h => sub h)
  have right (p : MvPolynomial ↥S K) :
      f (Ideal.Quotient.mk (initialSpanNative38 K m) (rename Subtype.val p)) = p :=
    DFunLike.congr_fun eq p
  exact ⟨f,fun p => ⟨_,right p⟩,right⟩

#print axioms coordinateQuotientNative38
end
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

