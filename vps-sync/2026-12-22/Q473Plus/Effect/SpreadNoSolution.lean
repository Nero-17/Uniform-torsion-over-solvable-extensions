import Q473Plus.Effect.PolynomialUnit
import Q473Plus.Effect.EmptyGeneric
namespace Q473Plus.Effect
open MvPolynomial
open scoped TensorProduct
variable {A σ : Type} [CommRing A] [IsDomain A] [Finite σ] {n : ℕ}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
theorem sub_of_field (K Ω : Type) [Field K] [Algebra A K] [IsFractionRing A K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (w : Fin n → MvPolynomial σ A)
    (h : ¬ ∃ x : σ → Ω, ∀ i, aeval x ((w i).map (algebraMap A K)) = 0)
    {T : Type} [CommRing T] (j : MvPolynomial σ A →+* T)
    (hu : ∀ a : nonZeroDivisors A, IsUnit ((j.comp C) a.val))
    (hz : ∀ i, j (w i) = 0) : Subsingleton T := by
  let l := IsLocalization.lift (S := K) (M := nonZeroDivisors A) (P := T) (g := j.comp C) hu
  let φ := eval₂Hom l (fun i : σ => j (X i))
  have eq : φ.comp (MvPolynomial.map (algebraMap A K)) = j := by
    ext i
    · change φ ((MvPolynomial.C i).map _) = _
      rw [map_C]
      simp only [φ,eval₂Hom_C]
      exact IsLocalization.lift_eq (S := K) (M := nonZeroDivisors A) (P := T) (g := j.comp C) hu i
    · simp [φ]
  by_contra! hn
  obtain ⟨c,hc⟩ := (polynomial_unit_certificate Ω _).mp h
  apply polynomial_unit_transfer _ c hc φ
  intro i
  exact (DFunLike.congr_fun eq (w i)).trans (hz i)
theorem spread_no_solution (K Ω : Type) [Field K] [Algebra A K] [IsFractionRing A K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (w : Fin n → MvPolynomial σ A)
    (h : ¬ ∃ x : σ → Ω, ∀ i, aeval x ((w i).map (algebraMap A K)) = 0) :
    ∃ a : A, a ≠ 0 ∧ C a ∈ Ideal.span (Set.range w) := by
  let I := Ideal.span (Set.range w)
  let S := MvPolynomial σ A ⧸ I
  let M := Algebra.algebraMapSubmonoid S (nonZeroDivisors A)
  let T := Localization M
  let j := (algebraMap S (Localization M)).comp (Ideal.Quotient.mk I)
  have hu : ∀ a : nonZeroDivisors A, IsUnit ((j.comp C) a.val) := by
    intro a
    exact IsLocalization.map_units (Localization M) (⟨algebraMap A S a.val,a.val,a.property,rfl⟩ : M)
  have sub : Subsingleton T := by
    refine sub_of_field K Ω w h j hu ?_
    intro i
    have z : Ideal.Quotient.mk I (w i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
    exact (congrArg (algebraMap S (Localization M)) z).trans (map_zero _)
  have e : algebraMap S (Localization M) 1 = algebraMap S (Localization M) 0 := sub.elim _ _
  obtain ⟨⟨b,hb⟩,he⟩ := (IsLocalization.eq_iff_exists M (Localization M)).mp e
  obtain ⟨a,ha,rfl⟩ := hb
  have hz : algebraMap A S a = 0 := by simpa using he
  exact ⟨a,nonZeroDivisors.ne_zero ha,Ideal.Quotient.eq_zero_iff_mem.mp hz⟩
#print axioms spread_no_solution
omit [Finite σ] [IsDomain A] in
theorem excludes_zeros {w : Fin n → MvPolynomial σ A} {a : A}
    (mem : C a ∈ Ideal.span (Set.range w))
    {k L : Type} [Field k] [Field L] [Algebra k L] (f : A →+* k) (ha : f a ≠ 0) :
    ¬ ∃ x : σ → L, ∀ i, aeval x ((w i).map f) = 0 := by
  rintro ⟨x,hx⟩
  let φ := (aeval x : MvPolynomial σ k →ₐ[k] L).toRingHom.comp (MvPolynomial.map f)
  have le : Ideal.span (Set.range w) ≤ RingHom.ker φ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hx i
  have hz : aeval x ((C a : MvPolynomial σ A).map f) = 0 := le mem
  rw [map_C,aeval_C] at hz
  exact ha ((map_eq_zero_iff _ (algebraMap k L).injective).mp hz)
#print axioms excludes_zeros
end Q473Plus.Effect
