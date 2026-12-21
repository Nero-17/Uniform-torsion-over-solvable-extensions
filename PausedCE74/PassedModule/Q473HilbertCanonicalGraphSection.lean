import Q473HilbertGraphCoordinateChoice
import Q473HilbertQuotientSectionInjection
namespace Q473Plus.Effect.Payload
open MvPolynomial
theorem hilbertCanonicalGraphSection473 {K J : Type} [Field K] {d : ℕ}
    (v : J → MvPolynomial (Fin d) K) :
    let ι : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin d ⊕ J) K :=
      aeval (fun i => X (Sum.inl i))
    let I := Ideal.span (Set.range (fun j => X (Sum.inr j) - ι (v j)))
    Function.Injective ((Ideal.Quotient.mkₐ K I).comp ι) := by
  intro ι I
  let r : MvPolynomial (Fin d ⊕ J) K →ₐ[K] MvPolynomial (Fin d) K :=
    aeval (Sum.elim (fun i => X i) v)
  have h : r.comp ι = AlgHom.id K _ := by
    ext i
    simp [r, ι]
  refine hilbertQuotientSectionInjection473 I ι r h ?_
  apply Ideal.span_le.mpr
  rintro _ ⟨j, rfl⟩
  apply RingHom.mem_ker.mpr
  exact hilbertGraphEquation473 ι r v h (fun j => by simp [r]) j

end Q473Plus.Effect.Payload
