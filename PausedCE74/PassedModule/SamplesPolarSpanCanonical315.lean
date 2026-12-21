import Mathlib

namespace Q473Plus.Effect.Payload
open MvPolynomial

theorem polarSpanCanonical315 {M : Type} [Field M] {a : ℕ}
    (I : Ideal (MvPolynomial (Fin a) M))
    [FiniteDimensional M (MvPolynomial (Fin a) M ⧸ I)] :
    ∃ (n : ℕ) (v : Fin n → MvPolynomial (Fin a) M),
      (1 : MvPolynomial (Fin a) M ⧸ I) ∈
        Submodule.span M (Set.range (fun k => Ideal.Quotient.mk I (v k))) ∧
      ∀ i j, Ideal.Quotient.mk I (v i) * Ideal.Quotient.mk I (X j) ∈
        Submodule.span M (Set.range (fun k => Ideal.Quotient.mk I (v k))) := by
  classical
  let b := Module.finBasis M (MvPolynomial (Fin a) M ⧸ I)
  choose v hv using fun i => Ideal.Quotient.mk_surjective (b i)
  have he : (fun i => Ideal.Quotient.mk I (v i)) = ⇑b := funext hv
  refine ⟨Module.finrank M (MvPolynomial (Fin a) M ⧸ I), v, ?_⟩
  rw [he, b.span_eq]
  exact ⟨Submodule.mem_top, fun _ _ => Submodule.mem_top⟩

#print axioms polarSpanCanonical315
end Q473Plus.Effect.Payload
