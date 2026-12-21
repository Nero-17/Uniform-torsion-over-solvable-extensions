import CadMark09

namespace Q473Plus.Cad
variable {G Γ P : Type} [Group G] [Group Γ] [Group P]

theorem stalk_comap_index09 (H S : Subgroup G) [H.FiniteIndex] :
    (H.comap S.subtype).index ≤ H.index := by
  let f : (S ⧸ H.comap S.subtype) → G ⧸ H :=
    Quotient.lift (fun x : S => (QuotientGroup.mk (x : G) : G ⧸ H)) (by
      intro x y h
      apply QuotientGroup.eq.mpr
      have hx := QuotientGroup.eq.mp (Quotient.sound h :
        (QuotientGroup.mk x : S ⧸ H.comap S.subtype) = QuotientGroup.mk y)
      exact hx)
  have inj : Function.Injective f := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b =>
        intro h
        apply QuotientGroup.eq.mpr
        have hx := QuotientGroup.eq.mp (show (QuotientGroup.mk (a : G) : G ⧸ H) =
          QuotientGroup.mk (b : G) from h)
        exact hx
  exact Nat.card_le_card_of_injective f inj

theorem StalkAction.marked_orbit_dvd09 {m : ℕ} [MulAction G (Fin m)] [MulAction P (Fin m)]
    (A : StalkAction G Γ (Fin m)) (i : Fin m) (ρ : P →* Γ) (surj : Function.Surjective ρ)
    (lift : MulAction.stabilizer P i →* MulAction.stabilizer G i)
    (comm : ∀ h : MulAction.stabilizer P i, A.onBlock i (lift h) = ρ h) :
    (A.onBlock i).range.index ∣ Nat.card (MulAction.orbit P i) := by
  rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer P i)]
  exact multisection_index ρ surj (A.onBlock i) (MulAction.stabilizer P i) lift comm

theorem StalkAction.degree_index09 {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    [IsAlgClosed Ω] [CharZero F] (E : IntermediateField F Ω) [FiniteDimensional F E]
    {m : ℕ} (hm : Module.finrank F E = m) [MulAction G (Fin m)] [MulAction P (Fin m)]
    (A : StalkAction G Γ (Fin m)) (σ : (Ω ≃ₐ[F] Ω) →* G)
    (τ : (Ω ≃ₐ[E] Ω) →* Γ) [σ.range.FiniteIndex]
    (ρ : P →* Γ) (surj : Function.Surjective ρ)
    (e : (E →ₐ[F] Ω) ≃ Fin m)
    (he : ∀ g : Ω ≃ₐ[F] Ω, e (g.toAlgHom.comp E.val) = σ g • e E.val)
    (hc : ∀ g : Ω ≃ₐ[E] Ω, A.act (σ (g.restrictScalars F)) (e E.val) = τ g)
    (lift : MulAction.stabilizer P (e E.val) →* MulAction.stabilizer G (e E.val))
    (comm : ∀ h : MulAction.stabilizer P (e E.val), A.onBlock (e E.val) (lift h) = ρ h) :
    τ.range.index ≤ σ.range.index * Module.finrank F E := by
  obtain ⟨fin,bound⟩ := A.marked_index09 (e E.val) ρ surj (e E.val) lift comm
  haveI : (A.onBlock (e E.val)).range.FiniteIndex := fin
  rw [← A.specialization_image E σ τ e he hc, hm]
  have hcard : Nat.card (Fin m) = m := by simp
  rw [hcard] at bound
  let S := MulAction.stabilizer G (e E.val)
  have pos : 0 < (σ.range.comap S.subtype).index :=
    Nat.pos_of_ne_zero (Subgroup.finiteIndex_iff.mp inferInstance)
  have pos' : 0 < (A.onBlock (e E.val)).range.index :=
    Nat.pos_of_ne_zero (Subgroup.finiteIndex_iff.mp fin)
  exact le_trans (Nat.le_of_dvd (Nat.mul_pos pos pos')
    (blockImage_index_dvd S (A.onBlock (e E.val)) σ.range))
    (Nat.mul_le_mul (stalk_comap_index09 σ.range S) bound)

end Q473Plus.Cad

