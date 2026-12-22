import Q473Plus.Effect.DimensionByIntegrality
namespace Q473Plus.Effect
open Order
theorem dim_le_integral_extension (R S : Type) [CommRing R] [IsDomain R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (inj : Function.Injective (algebraMap R S)) :
    ringKrullDim R ≤ ringKrullDim S := by
  let f := PrimeSpectrum.comap (algebraMap R S)
  have mono : StrictMono f := fun _ _ h => Ideal.IsIntegral.under_lt_under h
  have up : ∀ a b, f a < b → ∃ c, a < c ∧ f c = b := by
    intro a b h
    obtain ⟨q, hq, hprime, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime
      b.asIdeal a.asIdeal h.le
    let c : PrimeSpectrum S := ⟨q, hprime⟩
    have e : f c = b := PrimeSpectrum.ext he
    exact ⟨c, lt_of_le_of_ne hq (fun eq => h.ne (congrArg f eq |>.trans e)), e⟩
  obtain ⟨q,_,prime,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal R)
    (⊥ : Ideal S) (Ideal.comap_bot_of_injective _ inj).le
  let p : PrimeSpectrum S := ⟨q,prime⟩
  have hp : f p = ⊥ := PrimeSpectrum.ext he
  unfold ringKrullDim
  rw [← coheight_bot_eq_krullDim, ← hp, ← coheight_eq_of_strictMono f mono up]
  exact coheight_le_krullDim p

theorem normalize_coordinates (K S : Type) [Field K] [CommRing S] [Nontrivial S]
    [Algebra K S] [Algebra.FiniteType K S] :
    ∃ (d : ℕ) (x : Fin d → S), ringKrullDim S = d ∧
      Algebra.IsIntegral (Algebra.adjoin K (Set.range x)) S := by
  obtain ⟨d,f,inj,int⟩ := exists_integral_inj_algHom_of_fg K S
  let P := MvPolynomial (Fin d) K
  letI : Algebra P S := f.toRingHom.toAlgebra
  letI : Algebra.IsIntegral P S := ⟨int⟩
  have bound := dim_le_integral_extension P S inj
  have lower : (d : WithBot ENat) ≤ ringKrullDim S := by
    unfold P at bound
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field] at bound
    simpa using bound
  have hi : Algebra.IsIntegral (Algebra.adjoin K (Set.range (f ∘ MvPolynomial.X))) S := by
    rw [Algebra.adjoin_range_eq_range_aeval, ← MvPolynomial.aeval_unique f]
    letI : Algebra P f.range := f.rangeRestrict.toRingHom.toAlgebra
    letI : IsScalarTower P f.range S := IsScalarTower.of_algebraMap_eq' rfl
    exact ⟨fun x => (Algebra.IsIntegral.isIntegral (R := P) x).tower_top⟩
  exact ⟨d,_,le_antisymm (ringKrullDim_le_of_integral_adjoin _ hi) lower,hi⟩
#print axioms normalize_coordinates
end Q473Plus.Effect
