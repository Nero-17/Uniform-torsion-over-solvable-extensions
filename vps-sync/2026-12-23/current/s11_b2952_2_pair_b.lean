import Mathlib

namespace Q473.Branch2952

/-- The incidence fundamental group maps onto the stabilizer of a chosen
sheet of the connected cover. Evaluation is the pullback on that sheet. -/
theorem evaluation_projection {P I G Γ B : Type*}
    [Group P] [Group I] [Group G] [Group Γ] [MulAction G B]
    (ρ : P →* G) (ι : I →* P) (b : B)
    (cover : ∀ p, p ∈ ι.range ↔ ρ p • b = b)
    (π : MulAction.stabilizer G b →* Γ) (ev : I →* Γ)
    (pull : ∀ i, ev i = π ⟨ρ (ι i), (cover _).mp ⟨i, rfl⟩⟩) :
    ev.range = (ρ.range.comap (MulAction.stabilizer G b).subtype).map π := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨⟨ρ (ι i), (cover _).mp ⟨i, rfl⟩⟩, ⟨ι i, rfl⟩, (pull i).symm⟩
  · rintro ⟨g, hg, rfl⟩
    change (g : G) ∈ ρ.range at hg
    obtain ⟨p, hp⟩ := hg
    have fix : ρ p • b = b := by rw [hp]; exact g.property
    obtain ⟨i, rfl⟩ := (cover p).mpr fix
    refine ⟨i, (pull i).trans (congrArg π ?_)⟩
    exact Subtype.ext hp

/-- On the dense open, monodromy surjects onto Γ and the stabilizer of
a multisection sheet lifts to the incidence space. -/
theorem evaluation_index {I Γ U F : Type*} [Group I] [Group Γ] [Group U]
    [Finite F] [MulAction U F] (ev : I →* Γ) (q : U →* Γ)
    (onto : Function.Surjective q) (b : F)
    (liftSheet : ∀ u : U, u • b = b → ∃ i, ev i = q u) :
    ev.range.FiniteIndex ∧ ev.range.index ≤ Nat.card F := by
  classical
  have reps : ∀ x : Γ ⧸ ev.range, ∃ u : U, (↑(q u) : Γ ⧸ ev.range) = x := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨u, rfl⟩ := onto g
    exact ⟨u, rfl⟩
  choose r hr using reps
  let f : Γ ⧸ ev.range → F := fun x => r x • b
  have inj : Function.Injective f := by
    intro x y h
    change r x • b = r y • b at h
    have t : ((r x)⁻¹ * r y) • b = b := by
      rw [mul_smul, ← h, inv_smul_smul]
    apply (hr x).symm.trans
    refine Eq.trans ?_ (hr y)
    apply QuotientGroup.eq.mpr
    rw [← map_inv, ← map_mul]
    exact liftSheet _ t
  letI := Finite.of_injective f inj
  exact ⟨⟨(show 0 < Nat.card (Γ ⧸ ev.range) from Nat.card_pos).ne'⟩, Nat.card_le_card_of_injective f inj⟩

end Q473.Branch2952

