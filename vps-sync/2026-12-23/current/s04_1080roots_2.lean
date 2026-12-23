import Q473Plus.Effect.GeometricFibre
import Q473Plus.Effect.ResidueBaseChange
import Q473Plus.Effect.FibreEquations

namespace Q473Plus.Effect.Degree
open Polynomial

variable {K L ι : Type} [Field K] [Field L] [IsAlgClosed L] {e : ℕ}

/-- On the geometric chart the coefficient index is the exponent, starting at zero.
The same ordering of roots works functorially for all test algebras. -/
theorem geometric_chart_1080 (i : K →+* L) (E : Set (MvPolynomial ι K))
    (f : Polynomial L) (hm : f.Monic) (hs : f.Separable) (hd : f.natDegree = e) :
    (∀ F ∈ E, ∀ j : Fin e,
      MvPolynomial.map i ((universalResidue e F).coeff j.val) =
        (universalResidue e (MvPolynomial.map i F)).coeff j.val) ∧
    (∀ (p : ι → Polynomial L) (j : ι) (k : Fin e),
      encodeFibre e f p (.inr (j,k)) = (p j).coeff k.val) ∧
    ∃ r : Fin e → L, Function.Injective r ∧ (∀ k, f.eval (r k) = 0) ∧
      ∃ T : ∀ (R : Type) [CommRing R] [Algebra L R],
          algebraFibre f (MvPolynomial.map i '' E) R ≃
            (Fin e → algebraPoints (MvPolynomial.map i '' E) R),
        (∀ (R : Type) [CommRing R] [Algebra L R]
            (p : algebraFibre f (MvPolynomial.map i '' E) R) (k : Fin e) (j : ι),
          (T R p k).val j = (p.val j).eval (algebraMap L R (r k))) ∧
        (∀ (R : Type) [CommRing R] [Algebra L R]
            (y : Fin e → algebraPoints (MvPolynomial.map i '' E) R) (k : Fin e) (j : ι),
          (((T R).symm y).val j).eval (algebraMap L R (r k)) = (y k).val j) ∧
        (∀ (R S : Type) [CommRing R] [CommRing S] [Algebra L R] [Algebra L S]
            (φ : R →ₐ[L] S) (p : algebraFibre f (MvPolynomial.map i '' E) R)
            (k : Fin e) (j : ι),
          (T S (fibreMap f (MvPolynomial.map i '' E) hm φ p) k).val j =
            φ ((T R p k).val j)) := by
  refine ⟨?_, fun _ _ _ => rfl, ?_⟩
  · intro F _ j
    rw [← universalResidue_baseChange, coeff_map]
  obtain ⟨r, hr, hf⟩ := split_roots f hm hs hd
  let A := MvPolynomial.map i '' E
  let T : ∀ (R : Type) [CommRing R] [Algebra L R],
      algebraFibre f A R ≃ (Fin e → algebraPoints A R) :=
    fun R _ _ => Equiv.ofBijective (rootValues f A r hf)
      (rootValues_bijective (R := R) f A r hr hf hm hd)
  refine ⟨r, hr, hf, T, ?_, ?_, ?_⟩
  · intros
    rfl
  · intro R _ _ y k j
    exact congrArg (fun z : Fin e → algebraPoints A R => (z k).val j)
      ((T R).apply_symm_apply y)
  · intro R S _ _ _ _ φ p k j
    exact rootValues_natural f A r hf hm φ p k j

end Q473Plus.Effect.Degree
