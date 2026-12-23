import Mathlib

namespace Q473.CE74.Stable1466
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "F" => (Fin 4 → V)

theorem stable (L : Set V) (S : Submodule ℝ V) (a b p q : ℝ)
    (hp : 0 < p) (hq : 0 < q) (gap : p*q*a < b)
    (span : S = Submodule.span ℝ {v : V | v ∈ L ∧ ‖v‖ ≤ a})
    (short : ∀ v ∈ L, ‖v‖ < b → v ∈ S)
    (G : F ≃ₗ[ℝ] F)
    (integral : ∀ x : F, (∀ j, x j ∈ L) → ∀ j, (p*q) • G x j ∈ L)
    (zero : (0 : V) ∈ L)
    (bound : ∀ i : Fin 4, ∀ v : V, ∀ j, ‖G (Pi.single i v) j‖ ≤ ‖v‖)
    (E : Set F) (Tp Tq f : F ≃ₗ[ℝ] F)
    (factor : ∀ x, G x = Tq (f (Tp.symm x)))
    (pres : ∀ x, f x ∈ E ↔ x ∈ E) :
    let W := Submodule.pi Set.univ (fun _ : Fin 4 => S)
    G '' (↑W ∩ Tp '' E) = ↑W ∩ Tq '' E := by
  intro W
  have pos := mul_pos hp hq
  have one : ∀ i : Fin 4, ∀ v ∈ S, G (Pi.single i v) ∈ W := by
    intro i
    let H := G.toLinearMap.comp (LinearMap.single ℝ (fun _ : Fin 4 => V) i)
    suffices h : S ≤ W.comap H from fun v hv => h hv
    rw [span]
    apply Submodule.span_le.mpr
    intro v hv
    change G (Pi.single i v) ∈ W
    intro j _
    have hL : ∀ k, (Pi.single i v : F) k ∈ L := by
      intro k
      by_cases e : k = i
      · subst k; simpa using hv.1
      · simpa [Pi.single_eq_of_ne e] using zero
    have hs := short _ (integral _ hL j) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos pos]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((bound i v j).trans hv.2) pos.le) gap)
    change G (Pi.single i v) j ∈ S
    simpa only [smul_smul, inv_mul_cancel₀ pos.ne', one_smul] using S.smul_mem (p*q)⁻¹ hs
  have into : ∀ x ∈ W, G x ∈ W := by
    intro x hx
    have he : (∑ i : Fin 4, (Pi.single i (x i) : F)) = x := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← he, map_sum]
    exact W.sum_mem fun i _ => one i _ (hx i (Set.mem_univ i))
  let g : W →ₗ[ℝ] W := G.toLinearMap.restrict (show ∀ x ∈ W, G.toLinearMap x ∈ W from into)
  have sur : Function.Surjective g := (LinearMap.injective_iff_surjective (f := g)).mp
    (show Function.Injective g from fun _ _ h => Subtype.ext (G.injective (congrArg Subtype.val h)))
  ext y
  constructor
  · rintro ⟨x, ⟨hx, z, hz, rfl⟩, rfl⟩
    exact ⟨into _ hx, f z, (pres z).mpr hz, by simp [factor]⟩
  · rintro ⟨hy, z, hz, rfl⟩
    obtain ⟨x, hx⟩ := sur ⟨Tq z, hy⟩
    have he : G x = Tq z := congrArg Subtype.val hx
    refine ⟨x, ⟨x.property, Tp.symm x, (pres _).mp ?_, Tp.apply_symm_apply _⟩, he⟩
    rw [factor] at he
    rwa [Tq.injective he]

end Q473.CE74.Stable1466
