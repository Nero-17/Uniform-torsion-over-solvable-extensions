import Q473Plus.Effect.SpreadNoSolution
import Q473Plus.Effect.BoundedEquations
import Q473Plus.Effect.DegreeOpen
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {A J : Type} [CommRing A] [IsDomain A] {a b n d e : ℕ}
theorem spread_no_split (K Ω : Type) [Field K] [Algebra A K] [IsFractionRing A K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (D : Fin a ≃ {s : J →₀ ℕ // s.degree ≤ d})
    (E : Fin b ≃ {s : J →₀ ℕ // s.degree ≤ e})
    (T : Fin n ≃ {s : J →₀ ℕ // s.degree ≤ d+e})
    (F : MvPolynomial J A) (deg : F.totalDegree = d+e)
    (h : ¬ ∃ p q : MvPolynomial J Ω, p.totalDegree = d ∧ q.totalDegree = e ∧
      p*q = MvPolynomial.map (algebraMap K Ω) (MvPolynomial.map (algebraMap A K) F)) :
    ∃ u : A, u ≠ 0 ∧ ∀ (k L : Type) [Field k] [Field L] [Algebra k L]
      (f : A →+* k), f u ≠ 0 → (MvPolynomial.map f F).totalDegree = F.totalDegree →
      ¬ ∃ p q : MvPolynomial J L, p.totalDegree = d ∧ q.totalDegree = e ∧
        p*q = MvPolynomial.map (algebraMap k L) (MvPolynomial.map f F) := by
  classical
  have hd := (totalDegree_fraction K F).trans deg
  have ns : ¬ ∃ x : Fin a ⊕ Fin b → Ω, ∀ i,
      aeval x ((boundedEquations D E T F i).map (algebraMap A K)) = 0 := by
    simp only [boundedEquations_map]
    exact mt (boundedEquations_iff D E T _ hd).mp h
  obtain ⟨u,hu,mem⟩ := spread_no_solution K Ω (boundedEquations D E T F) ns
  refine ⟨u,hu,?_⟩
  intro k L _ _ _ f hf eq
  have ex := excludes_zeros (L := L) mem f hf
  simp only [boundedEquations_map] at ex
  exact mt (boundedEquations_iff D E T _ (eq.trans deg)).mpr ex
theorem finite_open {P : ℕ → ∀ k : Type, [Field k] → (A →+* k) → Prop} (n : ℕ)
    (h : ∀ i < n, ∃ a : A, a ≠ 0 ∧ ∀ (k : Type) [Field k] (f : A →+* k), f a ≠ 0 → P i k f) :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type) [Field k] (f : A →+* k), f a ≠ 0 → ∀ i < n, P i k f := by
  induction n with
  | zero => exact ⟨1,one_ne_zero,fun _ _ _ _ _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ n ih =>
    obtain ⟨u,hu,us⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨v,hv,vs⟩ := h n (Nat.lt_succ_self n)
    refine ⟨u*v,mul_ne_zero hu hv,?_⟩
    intro k _ f hf i hi
    rw [map_mul] at hf
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
    · exact us k f (left_ne_zero_of_mul hf) i hlt
    · exact vs k f (right_ne_zero_of_mul hf)
#print axioms spread_no_split
#print axioms finite_open
end Q473Plus.Effect.Atlas.Query
