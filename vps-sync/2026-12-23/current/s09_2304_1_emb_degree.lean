import Mathlib

namespace Q473.EmbDegree
open IntermediateField Module Matrix

variable {K E G I V : Type*} [Field K] [Field E] [AddCommGroup V] [Module E V]

theorem simultaneous (A : G → V →ₗ[E] V) (c : I → G → E)
    (hc : Function.Injective c) (v : I → V) (hn : ∀ i, v i ≠ 0)
    (hv : ∀ i x, A x (v i) = c i x • v i) : LinearIndependent E v := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    intro f h
    have hz : ∀ i ∈ s, f i = 0 := by
      intro i hi
      have hne : c i ≠ c a := hc.ne (by rintro rfl; contradiction)
      obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
      let B := A x - c a x • LinearMap.id
      have hb (j : I) : B (f j • v j) = (f j * (c j x - c a x)) • v j := by
        rw [map_smul, mul_smul, sub_smul]
        simp [B, hv]
      have ht := congrArg B h
      rw [map_sum, map_zero, Finset.sum_insert ha] at ht
      simp only [hb, sub_self, mul_zero, zero_smul, zero_add] at ht
      exact (mul_eq_zero.mp (ih (fun j => f j * (c j x - c a x)) ht i hi)).resolve_right
        (sub_ne_zero.mpr hx)
    rw [Finset.sum_insert ha, Finset.sum_eq_zero (fun i hi => by rw [hz i hi, zero_smul]),
      add_zero] at h
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (smul_eq_zero.mp h).resolve_right (hn _)
    · exact hz i hi

variable [Algebra K E] [CharZero K] [IsAlgClosed E] [Algebra.IsAlgebraic K E]
  {n : ℕ}

theorem degree (A : G → Matrix (Fin n) (Fin n) K) (χ : G → E) (v : Fin n → E)
    (hn : v ≠ 0)
    (hv : ∀ x, ((A x).map (algebraMap K E)).mulVec v = χ x • v) :
    let L := IntermediateField.adjoin K (Set.range χ)
    let c := fun (σ : L →ₐ[K] E) (x : G) =>
      σ ⟨χ x, IntermediateField.subset_adjoin K _ (Set.mem_range_self x)⟩
    Function.Injective c ∧
      (∃ w : (L →ₐ[K] E) → Fin n → E, LinearIndependent E w ∧
        ∀ σ x, ((A x).map (algebraMap K E)).mulVec (w σ) = c σ x • w σ) ∧
      1 ≤ finrank K L ∧ finrank K L ≤ n := by
  classical
  intro L c
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
  change v j ≠ 0 at hj
  let D := IntermediateField.adjoin K (Set.range v)
  have hD (i : Fin n) : v i ∈ D := IntermediateField.subset_adjoin K _ (Set.mem_range_self i)
  have hL : L ≤ D := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨x, rfl⟩
    have he := congrFun (hv x) j
    change (∑ i, algebraMap K E (A x j i) * v i) = χ x * v j at he
    rw [← mul_div_cancel_right₀ (χ x) hj, ← he]
    exact D.div_mem (D.sum_mem fun i _ => D.mul_mem (D.algebraMap_mem _) (hD i)) (hD j)
  letI : FiniteDimensional K D := IntermediateField.finiteDimensional_adjoin
    (fun _ _ => Algebra.IsIntegral.isIntegral _)
  letI : FiniteDimensional K L := FiniteDimensional.of_injective
    (IntermediateField.inclusion hL).toLinearMap (IntermediateField.inclusion hL).injective
  have hc : Function.Injective c := by
    intro σ τ h
    apply IntermediateField.adjoin_algHom_ext K
    rintro _ ⟨x, rfl⟩
    exact congrFun h x
  have hext (σ : L →ₐ[K] E) : ∃ φ : E →ₐ[K] E, φ.domRestrict L = σ :=
    IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := E) σ
  choose φ hφ using hext
  let w := fun (σ : L →ₐ[K] E) (i : Fin n) => φ σ (v i)
  have hw (σ : L →ₐ[K] E) : w σ ≠ 0 := by
    intro h
    apply hj
    apply (φ σ).injective
    rw [map_zero]
    exact congrFun h j
  have hwv (σ : L →ₐ[K] E) (x : G) :
      ((A x).map (algebraMap K E)).mulVec (w σ) = c σ x • w σ := by
    have hχ : φ σ (χ x) = c σ x :=
      DFunLike.congr_fun (hφ σ) ⟨χ x, IntermediateField.subset_adjoin K _ (Set.mem_range_self x)⟩
    funext i
    have h := congrArg (φ σ) (congrFun (hv x) i)
    simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      map_sum, map_mul, AlgHom.commutes, hχ, w] using h
  have hli := simultaneous (fun x => ((A x).map (algebraMap K E)).mulVecLin) c hc w hw hwv
  refine ⟨hc, ⟨w, hli, hwv⟩, Module.finrank_pos, ?_⟩
  simpa using hli.fintype_card_le_finrank

end Q473.EmbDegree
