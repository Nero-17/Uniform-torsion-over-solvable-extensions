import MarkingAvoidNative98
namespace Q473Plus.Lie.Grid.Model
open MvPolynomial
variable {F E : Type} [Group F] [Fintype F] [Field E] [Infinite E]

def markingFreePrime98 (q : PrimeSpectrum (MvPolynomial F E)) : Prop :=
  ∀ u : F, (∀ x : F, X (u*x) - X x ∈ q.asIdeal) → u = 1

theorem marking_prime98 (q : PrimeSpectrum (MvPolynomial F E)) (hq : markingFreePrime98 q) :
    ∃ P : MvPolynomial F E,
      (∀ g : F, rename (fun x => g*x) P ∉ q.asIdeal) ∧
      ∀ t : PrimeSpectrum (MvPolynomial F E), P ∉ t.asIdeal → markingFreePrime98 t := by
  classical
  let I := ⨅ t : {t : PrimeSpectrum (MvPolynomial F E) // ¬ markingFreePrime98 t}, t.val.asIdeal
  let φ := fun g : F => (Ideal.Quotient.mk q.asIdeal).comp
    (rename (R := E) (fun x => g*x)).toRingHom
  have av (g : F) : ∃ b ∈ I, φ g b ≠ 0 := by
    have moves (u : {u : F // u ≠ 1}) :
        ∃ x : F, X (g*(u.val*x)) - X (g*x) ∉ q.asIdeal := by
      by_contra! bad
      have eq : g * u.val * g⁻¹ = 1 := by
        apply hq
        intro y
        simpa only [mul_assoc,mul_inv_cancel_left] using bad (g⁻¹*y)
      apply u.property
      have h : g * u.val = g * 1 := by
        calc
          _ = (g * u.val * g⁻¹) * g := by rw [mul_assoc,inv_mul_cancel,mul_one]
          _ = _ := by rw [eq,one_mul,mul_one]
      exact mul_left_cancel h
    choose x hx using moves
    let b : MvPolynomial F E := ∏ u : {u : F // u ≠ 1}, (X (u.val*x u) - X (x u))
    refine ⟨b,?_,?_⟩
    · rw [← Ideal.span_singleton_le_iff_mem]
      apply le_iInf
      intro t
      rw [Ideal.span_singleton_le_iff_mem]
      by_contra hn
      apply t.property
      intro u fixed
      by_contra ne
      apply hn
      apply (Ideal.Quotient.eq_zero_iff_mem (I := t.val.asIdeal)).mp
      unfold b
      rw [map_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨u,ne⟩ : {u : F // u ≠ 1}))
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (fixed (x ⟨u,ne⟩))
    · unfold b
      rw [map_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro u _
      change Ideal.Quotient.mk q.asIdeal (rename (fun y => g*y)
        (X (u.val*x u) - X (x u))) ≠ 0
      rw [map_sub,rename_X,rename_X,Ne,Ideal.Quotient.eq_zero_iff_mem]
      exact hx u
  obtain ⟨P,hP,hn⟩ := marking_avoid98 (C : E →+* MvPolynomial F E) I φ av
  refine ⟨P,?_,?_⟩
  · intro g h
    exact hn g (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  · intro t ht
    by_contra h
    exact ht ((iInf_le (fun s : {s : PrimeSpectrum (MvPolynomial F E) // ¬ markingFreePrime98 s} =>
      s.val.asIdeal) ⟨t,h⟩ : I ≤ t.asIdeal) hP)

#print axioms marking_prime98
end Q473Plus.Lie.Grid.Model
