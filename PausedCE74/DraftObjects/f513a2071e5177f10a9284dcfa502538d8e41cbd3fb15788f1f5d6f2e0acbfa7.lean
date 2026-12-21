import Q473HilbertAffinePatches

open AlgebraicGeometry CategoryTheory
namespace Q473Plus.Effect.Payload

/-- A maximal length chain on the source contracts strictly by fibre
incomparability. A nonzero kernel would allow one more prime below it. -/
theorem hilbert473_injective_of_prime_chain
    {A B : Type} [CommRing A] [IsDomain A] [CommRing B]
    (f : A →+* B) (n : ℕ)
    (bound : ∀ c : Fin (n+2) → Ideal A, (∀ i, (c i).IsPrime) → ¬ StrictMono c)
    (p : Fin (n+1) → Ideal B) (prime : ∀ i, (p i).IsPrime)
    (chain : StrictMono p)
    (incomp : ∀ I J : Ideal B, I.IsPrime → J.IsPrime → I < J →
      Ideal.comap f I ≠ Ideal.comap f J) : Function.Injective f := by
  by_contra bad
  let c : Fin (n+1) → Ideal A := fun i => Ideal.comap f (p i)
  have nz : ∀ i, (⊥ : Ideal A) < c i := by
    intro i
    apply bot_lt_iff_ne_bot.mpr
    intro e
    apply bad
    intro a b hab
    have h : a - b ∈ c i := by
      change f (a-b) ∈ p i
      rw [map_sub, hab, sub_self]
      exact (p i).zero_mem
    rw [e] at h
    exact sub_eq_zero.mp (show a - b = 0 from h)
  have mono : StrictMono c := by
    intro i j hij
    exact lt_of_le_of_ne (Ideal.comap_mono (chain hij).le)
      (incomp _ _ (prime i) (prime j) (chain hij))
  apply bound (Fin.cons (⊥ : Ideal A) c)
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using (Ideal.bot_prime : (⊥ : Ideal A).IsPrime)
    · simpa using (prime j).comap f
  · intro i j
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases ?_ (fun b => ?_) j
      · exact fun h => (lt_irrefl _ h).elim
      · intro _
        simpa using nz b
    · refine Fin.cases ?_ (fun b => ?_) j
      · intro h
        exact (not_lt_of_ge (Fin.zero_le _) h).elim
      · intro h
        simpa using mono (Fin.succ_lt_succ_iff.mp h)

theorem hilbert473_patch_of_prime_chain
    {K A B : Type} [Field K] [CommRing A] [IsDomain A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {X Y : Scheme.{0}} (g : X ⟶ Y) (U : Set X)
    (f : A →ₐ[K] B) (n : ℕ)
    (bound : ∀ c : Fin (n+2) → Ideal A, (∀ i, (c i).IsPrime) → ¬ StrictMono c)
    (p : Fin (n+1) → Ideal B) (prime : ∀ i, (p i).IsPrime)
    (chain : StrictMono p)
    (ginj : Function.Injective g)
    (source : PrimeSpectrum B → X) (target : PrimeSpectrum A → Y)
    (sinj : Function.Injective source) (op : IsOpenMap target) (inside : ∀ t, source t ∈ U)
    (square : ∀ t, g (source t) = target (PrimeSpectrum.comap f.toRingHom t)) :
    ∃ W : Set Y, IsOpen W ∧ W.Nonempty ∧ W ⊆ g '' U :=
  by
    refine hilbert473_affine_patch g U f
      (hilbert473_injective_of_prime_chain f.toRingHom n bound p prime chain ?_)
      source target op inside square
    intro I J hI hJ lt eq
    let i : PrimeSpectrum B := ⟨I,hI⟩
    let j : PrimeSpectrum B := ⟨J,hJ⟩
    have e : PrimeSpectrum.comap f.toRingHom i = PrimeSpectrum.comap f.toRingHom j :=
      PrimeSpectrum.ext eq
    have ij : i = j := sinj (ginj ((square i).trans
      ((congrArg target e).trans (square j).symm)))
    exact lt.ne (congrArg PrimeSpectrum.asIdeal ij)

end Q473Plus.Effect.Payload

