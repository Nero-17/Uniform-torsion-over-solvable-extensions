import TowerCad20NonDense

namespace Q473Plus.Cad
open MvPolynomial

section Chart
variable {k S ι : Type*} [Field k] [CommRing S] [Algebra k S]

theorem cad_chart_aeval (z : ι → S) (y : S →ₐ[k] k) (v : ι → k) (i : ι)
    (hz : ∀ j, y (z j) = v j / v i) (P : MvPolynomial ι k) :
    y (aeval z P) = aeval (fun j => v j / v i) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, AlgHom.commutes]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, aeval_X, hp, hz]
end Chart

theorem cad_fraction_cross_mul
    {S K : Type*} [CommRing S] [IsDomain S] [Field K]
    (q : K →+* FractionRing S) (f : K) (hf : f ≠ 0) :
    ∃ a b : S, a ≠ 0 ∧ b ≠ 0 ∧
      algebraMap S (FractionRing S) a =
        q f * algebraMap S (FractionRing S) b := by
  obtain ⟨⟨a, b⟩, h⟩ :=
    IsLocalization.surj (nonZeroDivisors S) (q f)
  change q f * algebraMap S (FractionRing S) (b : S) =
    algebraMap S (FractionRing S) a at h
  have hb : (b : S) ≠ 0 := nonZeroDivisors.ne_zero b.property
  have hb' : algebraMap S (FractionRing S) (b : S) ≠ 0 := by
    intro he
    exact hb (IsFractionRing.injective S (FractionRing S) (he.trans (map_zero _).symm))
  refine ⟨a, b, ?_, hb, h.symm⟩
  intro ha
  rw [ha, map_zero] at h
  exact mul_ne_zero ((map_ne_zero q).mpr hf) hb' h

end Q473Plus.Cad
