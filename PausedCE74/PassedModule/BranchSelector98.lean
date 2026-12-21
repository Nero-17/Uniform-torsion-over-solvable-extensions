import SearchLift19Equations
namespace Q473Plus.Effect.FiniteProof.Lift19
open MvPolynomial
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

noncomputable def quotientChart98 (u v : K) : List (List (MvPolynomial (Fin 1) K) ×
    List (MvPolynomial (Fin 1) K)) := [([C v * X 0 - C u],[C v])]

theorem quotientChart98_iff (u v : K) (y : Fin 1 → Ω) :
    chartGraph (quotientChart98 u v) y ↔ v ≠ 0 ∧ y 0 = algebraMap K Ω (u / v) := by
  have eq : chartGraph (quotientChart98 u v) y ↔
      algebraMap K Ω v * y 0 - algebraMap K Ω u = 0 ∧ algebraMap K Ω v ≠ 0 := by
    simp [chartGraph,quotientChart98]
  rw [eq]
  constructor
  · rintro ⟨h,hv⟩
    refine ⟨fun e => hv (by rw [e,map_zero]),?_⟩
    rw [map_div₀,eq_div_iff hv,mul_comm]
    exact sub_eq_zero.mp h
  · rintro ⟨hv,h⟩
    have ne : algebraMap K Ω v ≠ 0 := by
      intro e
      exact hv ((algebraMap K Ω).injective (e.trans (map_zero _).symm))
    refine ⟨sub_eq_zero.mpr ?_,ne⟩
    rw [map_div₀] at h
    rw [mul_comm]
    exact (eq_div_iff ne).mp h

theorem quotientChart98_unique (u v : K) (hv : v ≠ 0) :
    ∃! y : Fin 1 → Ω, chartGraph (quotientChart98 u v) y := by
  refine ⟨fun _ => algebraMap K Ω (u / v),(quotientChart98_iff u v _).mpr ⟨hv,rfl⟩,?_⟩
  intro y hy
  funext i
  rw [Subsingleton.elim i (0 : Fin 1)]
  exact ((quotientChart98_iff u v y).mp hy).2

#print axioms quotientChart98_unique
end Q473Plus.Effect.FiniteProof.Lift19
