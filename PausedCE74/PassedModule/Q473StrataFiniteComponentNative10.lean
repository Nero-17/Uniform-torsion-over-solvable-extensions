import Q473StrataOpenFibre86
namespace Q473Plus.Effect.FiniteProof.Strat23Support
variable {A K : Type} [CommRing A] [Field K]

theorem finiteReducedPatchNative10 {m : ℕ} (p : Fin m → A) (s : A) (f : A →+* K) :
    ((∀ j, f (p j) = 0) ∧ f s ≠ 0) ↔
    ((Ideal.span (Set.range p)).radical ≤ RingHom.ker f ∧ f s ≠ 0) := by
  constructor
  · rintro ⟨hz,hs⟩
    have h : Ideal.span (Set.range p) ≤ RingHom.ker f := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact hz j
    refine ⟨?_,hs⟩
    intro a ha
    obtain ⟨n,hn⟩ := ha
    have e : f (a ^ n) = 0 := h hn
    rw [map_pow] at e
    exact (show IsNilpotent (f a) from ⟨n,e⟩).eq_zero
  · rintro ⟨h,hs⟩
    exact ⟨fun j => h (Ideal.le_radical (Ideal.subset_span (Set.mem_range_self j))),hs⟩

theorem finiteComponentFieldNative10 {ι : Type} [Fintype ι]
    (I : ι → Ideal A) (h : iInf I ≤ nilradical A)
    (f : A →+* K) : ∃ i, I i ≤ RingHom.ker f := by
  classical
  by_contra hn
  have bad : ∀ i, ∃ a ∈ I i, f a ≠ 0 := by
    intro i
    by_contra! hi
    exact hn ⟨i,fun a ha => RingHom.mem_ker.mpr (hi a ha)⟩
  choose a ha hf using bad
  have hp : (∏ i, a i) ∈ nilradical A := by
    apply h
    rw [Ideal.mem_iInf]
    intro i
    obtain ⟨c,hc⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    rw [hc,mul_comm]
    exact (I i).mul_mem_left c (ha i)
  have hz : IsNilpotent (∏ i, a i) := mem_nilradical.mp hp
  have he := (hz.map f).eq_zero
  rw [map_prod] at he
  exact (Finset.prod_ne_zero_iff.mpr (fun i _ => hf i)) he

theorem finiteComponentLiftNative10 {ι : Type} [Fintype ι]
    (I : ι → Ideal A) (h : iInf I ≤ nilradical A) (f : A →+* K) :
    ∃ i, ∃ g : (A ⧸ I i) →+* K, ∀ a, g (Ideal.Quotient.mk (I i) a) = f a := by
  obtain ⟨i,hi⟩ := finiteComponentFieldNative10 I h f
  exact ⟨i,Ideal.Quotient.lift (I i) f (fun _ ha => hi ha),fun _ => rfl⟩
end Q473Plus.Effect.FiniteProof.Strat23Support
