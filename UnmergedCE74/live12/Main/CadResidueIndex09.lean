import CadDegreeIndex09
import CadStalk09

namespace Q473Plus.Cad.StalkAction

variable {G Γ P : Type} [Group G] [Group Γ] [Group P]

theorem residue_index_bound09 {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    [IsAlgClosed Ω] [CharZero F] (E : IntermediateField F Ω) [FiniteDimensional F E]
    {m b d : ℕ} (hm : Module.finrank F E = m) [MulAction G (Fin m)] [MulAction P (Fin m)]
    (A : StalkAction G Γ (Fin m)) (σ : (Ω ≃ₐ[F] Ω) →* G) [σ.range.FiniteIndex]
    (ρ : P →* Γ) (surj : Function.Surjective ρ)
    (e : (E →ₐ[F] Ω) ≃ Fin m)
    (he : ∀ g : Ω ≃ₐ[F] Ω, e (g.toAlgHom.comp E.val) = σ g • e E.val)
    (lift : MulAction.stabilizer P (e E.val) →* MulAction.stabilizer G (e E.val))
    (comm : ∀ h : MulAction.stabilizer P (e E.val), A.onBlock (e E.val) (lift h) = ρ h)
    (hb : σ.range.index ≤ b) (hd : m ≤ d) :
    (A.residueAction09 E σ e he).range.index ≤ b * d := by
  exact (degree_index09 E hm A σ (A.residueAction09 E σ e he) ρ surj e he
    (fun _ => rfl) lift comm).trans (Nat.mul_le_mul hb (hm.le.trans hd))

end Q473Plus.Cad.StalkAction
