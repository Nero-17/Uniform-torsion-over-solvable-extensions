import s04_923_standard_span
import s04_923_standard_indep

namespace Q473.InitialDim923
open MvPolynomial

variable {σ K : Type*} [Finite σ] [Field K]
    (m : MonomialOrder σ) (J : Ideal (MvPolynomial σ K))

theorem initial_eq :
    Q473.Standard923.initial m J = Q473.CE74.Standard923.initial m J := by
  unfold Q473.Standard923.initial Q473.CE74.Standard923.initial
  apply congrArg (Ideal.span (α := MvPolynomial σ K))
  ext p
  constructor
  · rintro ⟨f, hf, hn, rfl⟩
    exact ⟨m.degree f, ⟨f, ⟨hf, hn⟩, rfl⟩, rfl⟩
  · rintro ⟨d, ⟨f, ⟨hf, hn⟩, rfl⟩, rfl⟩
    exact ⟨f, hf, hn, rfl⟩

theorem standard_eq :
    Q473.Standard923.standard m J = Q473.CE74.Standard923.standard m J := by
  unfold Q473.Standard923.standard Q473.CE74.Standard923.standard
  rw [initial_eq m J]

theorem finrank_eq [Module.Finite K (MvPolynomial σ K ⧸ J)] :
    Module.finrank K (MvPolynomial σ K ⧸ J) =
      (Q473.Standard923.standard m J).ncard := by
  obtain ⟨hf, lower⟩ := Q473.Standard923.finite_bound m J
  apply le_antisymm _ lower
  rw [standard_eq m J] at hf ⊢
  letI := hf.fintype
  simpa only [Set.fintypeCard_eq_ncard] using
    (Q473.CE74.Standard923.standard_bound m J).2

end Q473.InitialDim923
