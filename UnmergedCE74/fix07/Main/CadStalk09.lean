import Q473Plus.BettiTypes

namespace Q473Plus.Cad.StalkAction
variable {F Ω G Γ ι : Type} [Field F] [Field Ω] [Algebra F Ω]
  [Group G] [Group Γ] [MulAction G ι]

def residueAction09 (A : StalkAction G Γ ι) (E : IntermediateField F Ω)
    (σ : (Ω ≃ₐ[F] Ω) →* G) (e : (E →ₐ[F] Ω) ≃ ι)
    (he : ∀ g : Ω ≃ₐ[F] Ω, e (g.toAlgHom.comp E.val) = σ g • e E.val) :
    (Ω ≃ₐ[E] Ω) →* Γ where
  toFun g := A.act (σ (g.restrictScalars F)) (e E.val)
  map_one' := by
    change A.act (σ 1) (e E.val) = 1
    rw [map_one, A.one]
  map_mul' g h := by
    change A.act (σ (g.restrictScalars F * h.restrictScalars F)) (e E.val) =
      A.act (σ (g.restrictScalars F)) (e E.val) * A.act (σ (h.restrictScalars F)) (e E.val)
    have fixed : σ (h.restrictScalars F) • e E.val = e E.val := by
      rw [← he, (residue_stabilizer E _).mpr (fun x => h.commutes x)]
    rw [map_mul, A.mul, fixed]

theorem residueAction09_range (A : StalkAction G Γ ι) (E : IntermediateField F Ω)
    (σ : (Ω ≃ₐ[F] Ω) →* G) (e : (E →ₐ[F] Ω) ≃ ι)
    (he : ∀ g : Ω ≃ₐ[F] Ω, e (g.toAlgHom.comp E.val) = σ g • e E.val) :
    (A.residueAction09 E σ e he).range =
      blockImage (MulAction.stabilizer G (e E.val)) (A.onBlock (e E.val)) σ.range :=
  (A.specialization_image E σ (A.residueAction09 E σ e he) e he (fun _ => rfl)).symm

end Q473Plus.Cad.StalkAction

namespace Q473Plus
open TopologicalSpace
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
variable {p g : ℕ} [Fact p.Prime]
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]

theorem betti_of_stalk_action09 {Y k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (t : Set k) (K : IntermediateField (IntermediateField.adjoin ℚ t) k)
    (I : Type) [DecidableEq I] [Fintype I]
    {C G ι : Type} [TopologicalSpace C] [TopologicalSpace.NoetherianSpace C]
    [Group G] [_root_.Finite ι] [MulAction G ι]
    {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    (cfg : Y → C) (A : Cad.StalkAction G Ambient ι)
    (E : Y → IntermediateField F Ω) (σ : Y → (Ω ≃ₐ[F] Ω) →* G)
    (e : ∀ x, (E x →ₐ[F] Ω) ≃ ι)
    (he : ∀ x, ∀ g : Ω ≃ₐ[F] Ω,
      e x (g.toAlgHom.comp (E x).val) = σ x g • e x (E x).val)
    (charts : Cad.BettiCharts p I cfg (fun x => (σ x).range) t K) :
    BettiRealization (fun x => Cad.blockImage (MulAction.stabilizer G (e x (E x).val))
      (A.onBlock (e x (E x).val)) (σ x).range) t K := by
  exact ⟨I,inferInstance,inferInstance,C,G,ι,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,F,Ω,inferInstance,inferInstance,inferInstance,
    cfg,A,E,σ,(fun x => A.residueAction09 (E x) (σ x) (e x) (he x)),e,
    (fun x => A.residueAction09_range (E x) (σ x) (e x) (he x)),he,fun _ _ => rfl,charts⟩

end Q473Plus

