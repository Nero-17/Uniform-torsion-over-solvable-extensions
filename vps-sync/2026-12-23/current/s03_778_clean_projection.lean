import Mathlib
import s03_778_equiv
import s03_778_reduce
import s03_778_realize
import s03_778_action
import s03_778_group_iso
import s03_782_pair_reduce
import s03_782_pair_stab
import s03_778_outside

noncomputable section
namespace Q473.CE74.CleanProjection778
open Matrix Q473Plus.Surface778 Q473.Blocks782 Q473.Projection772
open Action778 GroupIso Factor782
open scoped commutatorElement
set_option maxHeartbeats 800000

abbrev Sp (R : Type*) [CommRing R] := symplecticGroup (Fin 2) R

theorem transEquiv_isometry {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    (P : W →ₗ[R] W →ₗ[R] R) (alt : ∀ z, P z z = 0) (v : W) (a : R) (x y : W) :
    P (transEquiv P v a alt x) (transEquiv P v a alt y) = P x y := by
  have cross : P y v + P v y = 0 := by
    simpa only [map_add, LinearMap.add_apply, alt, zero_add, add_zero] using alt (v + y)
  have skew : P y v = -P v y := eq_neg_of_add_eq_zero_left cross
  rw [transEquiv_apply, transEquiv_apply]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, alt, skew]
  ring

theorem integral_matrix {R : Type} [CommRing R] (v : Fin 4 → R) (a : R) :
    ∃ g : Sp R, ∀ u : Fin 4 → R, g.val *ᵥ Reduction.align R u =
      Reduction.align R (u + (a * Reduction.form R u v) • v) := by
  let L := Reduction.align R
  let t := transEquiv (Reduction.form R) v a Reduction.alt
  let e := L.symm.trans (t.trans L)
  have act (x) : e (L x) = L (t x) := by
    change L (t (L.symm (L x))) = _
    rw [LinearEquiv.symm_apply_apply]
  have iso (x y : I₄ → R) :
      e x ⬝ᵥ (J (Fin 2) R *ᵥ e y) = x ⬝ᵥ (J (Fin 2) R *ᵥ y) := by
    obtain ⟨u, rfl⟩ := L.surjective x
    obtain ⟨z, rfl⟩ := L.surjective y
    rw [act, act]
    exact (Reduction.form_eq_J (t u) (t z)).symm.trans
      ((transEquiv_isometry (Reduction.form R) Reduction.alt v a u z).trans
        (Reduction.form_eq_J u z))
  obtain ⟨g, hg⟩ := symplectic_realize_778 e iso
  exact ⟨g, fun u => (hg _).trans (act u)⟩

variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem matrix_lift (w : I₄ → ZMod ℓ) (b : ZMod ℓ) :
    ∃ g : Sp (PadicInt ℓ), ∀ x : I₄ → ZMod ℓ,
      (Action778.reduction (Reduction.r ℓ) g).val *ᵥ x =
      x + (b * (x ⬝ᵥ (J (Fin 2) (ZMod ℓ) *ᵥ w))) • w := by
  have onto : Function.Surjective ((Reduction.align (ZMod ℓ)) ∘ (Reduction.p ℓ)) :=
    (Reduction.align (ZMod ℓ)).surjective.comp (Reduction.hp ℓ)
  obtain ⟨v, hv⟩ := onto w
  obtain ⟨a, ha⟩ := Reduction.hr ℓ b
  obtain ⟨g, hg⟩ := integral_matrix v a
  refine ⟨g, ?_⟩
  intro x
  obtain ⟨u, hu⟩ := onto x
  rw [← hu, ← hv]
  change (Action778.reduction (Reduction.r ℓ) g).val *ᵥ
    (Reduction.r ℓ ∘ Reduction.align (PadicInt ℓ) u) = _
  rw [← Action778.compatible, hg]
  change Reduction.align (ZMod ℓ) (Reduction.p ℓ (u + (a * Reduction.form (PadicInt ℓ) u v) • v)) =
    Reduction.align (ZMod ℓ) (Reduction.p ℓ u) +
      (b * (Reduction.align (ZMod ℓ) (Reduction.p ℓ u) ⬝ᵥ
        (J (Fin 2) (ZMod ℓ) *ᵥ Reduction.align (ZMod ℓ) (Reduction.p ℓ v)))) •
        Reduction.align (ZMod ℓ) (Reduction.p ℓ v)
  rw [map_add, Reduction.hs, map_mul, ha, Reduction.hb, map_add, map_smul, Reduction.form_eq_J]

theorem mem_range (w : I₄ → ZMod ℓ) (b : ZMod ℓ) (A : Sp (ZMod ℓ))
    (h : ∀ x, A.val *ᵥ x = x + (b * (x ⬝ᵥ (J (Fin 2) (ZMod ℓ) *ᵥ w))) • w) :
    A ∈ (Action778.reduction (Reduction.r ℓ)).range := by
  obtain ⟨g, hg⟩ := matrix_lift ℓ w b
  exact ⟨g, Action778.faithful _ _ fun x => (hg x).trans (h x).symm⟩

theorem generator_action {K : Type} [Field K] (v : V K) (a : K) (x : I₄ → K) :
    (Φ K (tr v a)).val *ᵥ x =
      x + (-a * (x ⬝ᵥ (J (Fin 2) K *ᵥ C K v))) • C K v := by
  obtain ⟨u, rfl⟩ := (C K).surjective x
  rw [apply_coords]
  change Reduction.align K (MoveCoords.E K (Move782.transvection v a u)) = _
  rw [MoveCoords.conjugate, transEquiv_apply, map_add, map_smul, Reduction.form_eq_J]
  rfl

theorem all_generated {K : Type} [Field K] (g : symp K) : g ∈ generated K := by
  obtain ⟨h, hh, h₁, h₃⟩ := PairReduce782.pair_reduce g
  have hm := PairStab782.pair_stab (h * g) h₁ h₃
  simpa only [inv_mul_cancel_left] using
    (generated K).mul_mem ((generated K).inv_mem hh) hm

theorem reduction_surjective :
    Function.Surjective (Action778.reduction (Reduction.r ℓ)) := by
  let P := (Action778.reduction (Reduction.r ℓ)).range.comap (Φ (ZMod ℓ)).toMonoidHom
  have inc : generated (ZMod ℓ) ≤ P := by
    unfold generated
    apply (Subgroup.closure_le _).2
    rintro _ ⟨v,a,rfl⟩
    exact mem_range ℓ (C (ZMod ℓ) v) (-a) (Φ (ZMod ℓ) (tr v a)) (generator_action v a)
  intro A
  obtain ⟨g, rfl⟩ := (Φ (ZMod ℓ)).surjective A
  exact inc (all_generated g)

theorem commutator_projection {ι : Type*} [DecidableEq ι] {G : ι → Type*}
    [∀ i, Group (G i)] {D : Type*} [Group D]
    (S : Finset ι) (U : ∀ i, Subgroup (G i)) (χ : (∀ i, G i) →* D)
    (hD : Nat.card D = 2) (i : ι) (hi : i ∉ S) (j : Sp (PadicInt ℓ) →* G i) :
    Subgroup.closure {z : Sp (ZMod ℓ) | ∃ x y : Sp (ZMod ℓ), x * y * x⁻¹ * y⁻¹ = z} ≤
      (((restricted S U ⊓ χ.ker).map (coordinate i)).comap j).map
        (Action778.reduction (Reduction.r ℓ)) := by
  apply (Subgroup.closure_le _).2
  rintro _ ⟨x,y,rfl⟩
  obtain ⟨a,rfl⟩ := reduction_surjective ℓ x
  obtain ⟨b,rfl⟩ := reduction_surjective ℓ y
  refine ⟨a * b * a⁻¹ * b⁻¹, ?_, by simp only [map_mul, map_inv]⟩
  change j (a * b * a⁻¹ * b⁻¹) ∈ (restricted S U ⊓ χ.ker).map (coordinate i)
  simp only [map_mul, map_inv]
  exact (outside_commutator S U χ hD i hi (j a) (j b)).2

theorem derived_le_projection {ι : Type*} [DecidableEq ι] {G : ι → Type*}
    [∀ i, Group (G i)] {D : Type*} [Group D]
    (S : Finset ι) (U : ∀ i, Subgroup (G i)) (χ : (∀ i, G i) →* D)
    (hD : Nat.card D = 2) (i : ι) (hi : i ∉ S) (j : Sp (PadicInt ℓ) →* G i) :
    ⁅(⊤ : Subgroup (Sp (ZMod ℓ))), (⊤ : Subgroup (Sp (ZMod ℓ)))⁆ ≤
      (((restricted S U ⊓ χ.ker).map (coordinate i)).comap j).map
        (Action778.reduction (Reduction.r ℓ)) := by
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  apply commutator_projection ℓ S U χ hD i hi j
  exact Subgroup.subset_closure ⟨x,y, rfl⟩

#print axioms derived_le_projection
#print axioms transEquiv_isometry
#print axioms integral_matrix
#print axioms matrix_lift
#print axioms mem_range
#print axioms generator_action
#print axioms all_generated
#print axioms reduction_surjective
#print axioms commutator_projection
end Q473.CE74.CleanProjection778
end
