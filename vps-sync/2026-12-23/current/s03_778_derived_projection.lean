import s03_778_group_iso
import s03_778_matrix_lift
import s03_782_pair_reduce
import s03_782_pair_stab
import s03_778_outside

namespace Q473.CE74.DerivedProjection778
open Matrix Q473Plus.Surface778 Q473.Blocks782 Q473.Projection772

variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem reduction_surjective :
    Function.Surjective (Action778.reduction (Reduction.r ℓ)) := by
  have inc : Factor782.generated (ZMod ℓ) ≤
      (Action778.reduction (Reduction.r ℓ)).range.comap
        (GroupIso.Φ (ZMod ℓ)).toMonoidHom := by
    rw [Factor782.generated, Subgroup.closure_le]
    rintro _ ⟨v, a, rfl⟩
    change GroupIso.Φ (ZMod ℓ) (Factor782.tr v a) ∈ (Action778.reduction (Reduction.r ℓ)).range
    apply MatrixLift778.mem_range ℓ (GroupIso.C (ZMod ℓ) v) (-a)
      (GroupIso.Φ (ZMod ℓ) (Factor782.tr v a))
    intro x
    obtain ⟨y, rfl⟩ := (GroupIso.C (ZMod ℓ)).surjective x
    rw [GroupIso.apply_coords]
    change Reduction.align (ZMod ℓ)
      (MoveCoords.E (ZMod ℓ) (Move782.transvection v a y)) = _
    rw [MoveCoords.conjugate, transEquiv_apply, map_add, map_smul, Reduction.form_eq_J] <;> rfl
  intro A
  obtain ⟨g, rfl⟩ := (GroupIso.Φ (ZMod ℓ)).surjective A
  obtain ⟨h, hh, ha, hb⟩ := PairReduce782.pair_reduce g
  have hg := PairStab782.pair_stab (h * g) ha hb
  have hm := (Factor782.generated (ZMod ℓ)).mul_mem
    ((Factor782.generated (ZMod ℓ)).inv_mem hh) hg
  rw [inv_mul_cancel_left] at hm
  exact inc hm

variable {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, Group (G i)]
  {D : Type*} [Group D]

theorem derived_projection (S : Finset ι) (U : ∀ i, Subgroup (G i))
    (χ : (∀ i, G i) →* D) (hD : Nat.card D = 2) (i : ι) (hi : i ∉ S)
    (j : symplecticGroup (Fin 2) (PadicInt ℓ) →* G i) :
    Subgroup.closure {g : symplecticGroup (Fin 2) (ZMod ℓ) |
      ∃ x y : symplecticGroup (Fin 2) (ZMod ℓ), x * y * x⁻¹ * y⁻¹ = g} ≤
      (((restricted S U ⊓ χ.ker).map (coordinate i)).comap j).map
        (Action778.reduction (Reduction.r ℓ)) := by
  rw [Subgroup.closure_le]
  rintro _ ⟨x, y, rfl⟩
  obtain ⟨a, rfl⟩ := reduction_surjective ℓ x
  obtain ⟨b, rfl⟩ := reduction_surjective ℓ y
  refine ⟨a * b * a⁻¹ * b⁻¹, ?_, by simp only [map_mul, map_inv]⟩
  change j (a * b * a⁻¹ * b⁻¹) ∈ (restricted S U ⊓ χ.ker).map (coordinate i)
  simp only [map_mul, map_inv]
  exact (outside_commutator S U χ hD i hi (j a) (j b)).2

end Q473.CE74.DerivedProjection778
