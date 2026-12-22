import Q473Plus.Effect.AbsoluteFrame
namespace Q473Plus.Effect.Payload
open Height
variable {K L : Type} [Field K] [NumberField K] [Field L] [CharZero L]
    [Algebra.IsAlgebraic ℚ L] {n : ℕ}

theorem absolute_map (ext : NormalizedExtension) (f : K →+* L) (x : Fin n → K) :
    absolute (fun i => f (x i)) = logHeight x / Module.finrank ℚ K := by
  let g := f.toRatAlgHom
  let E := g.fieldRange
  let e : K ≃ₐ[ℚ] E := AlgEquiv.ofInjectiveField g
  haveI : FiniteDimensional ℚ E := Module.Finite.of_surjective e.toLinearMap e.surjective
  haveI : NumberField E := NumberField.mk
  exact (absolute_in ext _ E (fun i => e (x i)) (fun _ => rfl)).trans (ext e.toRingEquiv.toRingHom x)

noncomputable def coordHeight (vs : List L) : ℝ := absolute vs.get

theorem coord_ofFn (ext : NormalizedExtension) (v : Fin n → L) :
    coordHeight (List.ofFn v) = absolute v := by
  let e : Fin (List.ofFn v).length ≃ Fin n := finCongr List.length_ofFn
  let E := IntermediateField.adjoin ℚ (Set.range v)
  haveI : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin
    (fun _ _ => Algebra.IsIntegral.isIntegral _)
  haveI : NumberField E := NumberField.mk
  let z : Fin n → E := fun i => ⟨v i,IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩⟩
  have he (i) : ((z (e i)) : L) = (List.ofFn v).get i := by
    simp [List.get_eq_getElem,z,e];rfl
  rw [coordHeight,absolute_in ext _ E (z ∘ e) he,absolute_in ext v E z (fun _ => rfl),
    logHeight_comp_equiv]

variable {V : Type} [AddCommGroup V] [Module L V]

def fibreLists (s : Fin n → V) : Set (List L) :=
  {vs | ∃ e : V ≃ₗ[L] L, vs = List.ofFn (fun i => e (s i))}

theorem fibre_height (ext : NormalizedExtension) (s : Fin n → V)
    (u v : List L) (hu : u ∈ fibreLists (L := L) s) (hv : v ∈ fibreLists (L := L) s) :
    coordHeight u = coordHeight v := by
  obtain ⟨a,rfl⟩ := hu
  obtain ⟨b,rfl⟩ := hv
  let c := b (a.symm 1)
  have hc : c ≠ 0 := by simp [c]
  have h : (fun i => b (s i)) = c • (fun i => a (s i)) := by
    funext i
    change b (s i) = b (a.symm 1) * a (s i)
    rw [mul_comm,← smul_eq_mul,← map_smul,← map_smul,smul_eq_mul,mul_one,
      LinearEquiv.symm_apply_apply]
  rw [coord_ofFn ext,coord_ofFn ext,h,absolute_scale ext _ _ hc]
end Q473Plus.Effect.Payload
