import Q473Plus.Effect.ChartFrame
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable {X : Scheme.{0}} {K R L : Type} [Field K] [CommRing R] [Field L]
  [Algebra K R] [Algebra K L] (j : Spec (CommRingCat.of R) ⟶ X)
  (M : X.Modules) {n : ℕ} (s : Fin n → Γ(M,⊤))

theorem rank_one_values (z : Fin n → R) (a : ChartFrame j M s z) (v : R →ₐ[K] L)
    (rank : Module.finrank L (atPoint M (chartPoint j v)) = 1)
    (gen : ∃ i, fibreValue M (chartPoint j v) (s i) le_rfl ≠ 0) :
    List.ofFn (fun i => v (z i)) ∈
      fibreLists (L := L) (sheafFibre M (chartPoint j v) s).s := by
  obtain ⟨i,hi⟩ := gen
  have nz : fibreValue M (chartPoint j v) a.u (in_chart j v a.hj) ≠ 0 := by
    intro bad
    apply hi
    rw [fibre_res M _ _ (in_chart j v a.hj),a.localEq,fibre_smul,bad,smul_zero]
  exact chart_frame_values j M s z a v (FiniteDimensional.basisSingleton Unit rank _ nz)
    (FiniteDimensional.basisSingleton_apply Unit rank _ nz ())
end Q473Plus.Effect.Payload
