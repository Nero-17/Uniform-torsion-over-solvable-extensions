import MarkingPrimeNative98
namespace Q473Plus.Lie.Grid.Model
open MvPolynomial
variable {F E : Type} [Group F] [Fintype F] [Field E] [Infinite E]

theorem marking_spectrum_cover98 (q : PrimeSpectrum (MvPolynomial F E)) :
    markingFreePrime98 q ↔ ∃ P : MvPolynomial F E,
      q ∈ PrimeSpectrum.basicOpen P ∧
      (∀ t : PrimeSpectrum (MvPolynomial F E), t ∈ PrimeSpectrum.basicOpen P →
        markingFreePrime98 t) ∧
      ∀ u : F, rename (fun x => u*x) P = P := by
  classical
  constructor
  · intro hq
    obtain ⟨P,hp,hs⟩ := marking_prime98 q hq
    let Q := ∏ u : F, rename (fun x => u*x) P
    refine ⟨Q,?_,?_,?_⟩
    · change Q ∉ q.asIdeal
      intro hz
      have hn : Ideal.Quotient.mk q.asIdeal Q ≠ 0 := by
        unfold Q
        rw [map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun u _ => fun he =>
          hp u (Ideal.Quotient.eq_zero_iff_mem.mp he)
      exact hn (Ideal.Quotient.eq_zero_iff_mem.mpr hz)
    · intro t ht
      apply hs t
      intro he
      apply ht
      have hm : rename (R := E) (fun x : F => 1*x) = AlgHom.id E (MvPolynomial F E) := by
        ext i
        simp
      change Q ∈ t.asIdeal
      apply (Ideal.Quotient.eq_zero_iff_mem (I := t.asIdeal)).mp
      unfold Q
      rw [map_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ (1 : F))
      rw [hm]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr he
    · intro u
      unfold Q
      rw [map_prod]
      refine Fintype.prod_equiv (Equiv.mulLeft u) _ _ ?_
      intro t
      have eq : (rename (R := E) (fun x => u*x)).comp (rename (fun x => t*x)) =
          rename (fun x => (u*t)*x) := by
        ext x
        simp [mul_assoc]
      exact DFunLike.congr_fun eq P
  
  · rintro ⟨P,hq,hs,_⟩
    exact hs q hq

#print axioms marking_spectrum_cover98
end Q473Plus.Lie.Grid.Model
