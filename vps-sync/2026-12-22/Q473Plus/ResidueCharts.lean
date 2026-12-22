import Q473Plus.FrameInduction
import Q473Plus.CoverCoordinates

namespace Q473Plus
open Cad TopologicalSpace
noncomputable section
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]

/-- Conjugate the automorphisms on the chosen common closure back to the
closure on which the residue representation is given. -/
def residueTransport (E : IntermediateField F Ω)
    (u : AlgebraicClosure E ≃ₐ[E] Ω) :
    (Ω ≃ₐ[E] Ω) →* (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) where
  toFun s := u.trans (s.trans u.symm)
  map_one' := by
    ext z
    change u.symm (u z) = z
    exact u.symm_apply_apply _
  map_mul' := by
    intro s t
    ext z
    change u.symm (s (t (u z))) = u.symm (s (u (u.symm (t (u z)))))
    rw [u.apply_symm_apply]

theorem residueTransport_surjective (E : IntermediateField F Ω)
    (u : AlgebraicClosure E ≃ₐ[E] Ω) :
    Function.Surjective (residueTransport E u) := by
  intro s
  refine ⟨u.symm.trans (s.trans u), ?_⟩
  ext z
  change u.symm (u (s (u.symm (u z)))) = s z
  rw [u.symm_apply_apply, u.symm_apply_apply]

variable {p g : ℕ} [Fact p.Prime]
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]

theorem betti_of_residue_charts [IsGalois F Ω]
    {Y : Type} {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {t : Set k}
    {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    {I C ι : Type} [DecidableEq I] [Fintype I]
    [TopologicalSpace C] [NoetherianSpace C] [Finite ι]
    (cfg : Y → C) (E : Y → IntermediateField F Ω)
    (e : ∀ x, (E x →ₐ[F] Ω) ≃ ι)
    (u : ∀ x, AlgebraicClosure (E x) ≃ₐ[E x] Ω)
    (τ : ∀ x, (AlgebraicClosure (E x) ≃ₐ[E x] AlgebraicClosure (E x)) →* Ambient)
    (charts : AffineBettiCharts p I cfg
      (fun x => (configurationRep (E x) (e x)
        ((τ x).comp (residueTransport (E x) (u x)))).range) t K) :
    BettiRealization (fun x => (τ x).range) t K := by
  apply betti_of_configuration cfg E e
    (fun x => (τ x).comp (residueTransport (E x) (u x))) _ charts.toBetti
  intro x
  ext a
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨residueTransport (E x) (u x) s, rfl⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨b, rfl⟩ := residueTransport_surjective (E x) (u x) s
    exact ⟨b, rfl⟩

end
end Q473Plus

