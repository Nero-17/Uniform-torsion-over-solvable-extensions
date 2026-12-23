import Mathlib

theorem s05_stable_iso {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : (Fin 4 → V) ≃ₗ[ℝ] (Fin 4 → V))
    (hG : ∀ z, (∑ j, ‖G z j‖ ^ 2) = ∑ j, ‖z j‖ ^ 2)
    (A B : Set (Fin 4 → V)) (h : G '' A = B) :
    ∃ e : A ≃ B, (∀ x : A, (e x).val = G x.val) ∧
      ∀ x y : A, (∑ j, ‖(e x).val j - (e y).val j‖ ^ 2) =
        ∑ j, ‖x.val j - y.val j‖ ^ 2 := by
  let e : A ≃ B :=
    { toFun := fun x => ⟨G x.val, h ▸ Set.mem_image_of_mem G x.property⟩
      invFun := fun y => ⟨G.symm y.val, by
        have hy : y.val ∈ G '' A := by rw [h]; exact y.property
        obtain ⟨z, hz, he⟩ := hy
        rw [← he, G.symm_apply_apply]
        exact hz⟩
      left_inv := fun x => Subtype.ext (G.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (G.apply_symm_apply y.val) }
  have he : ∀ z : A, (e z).val = G z.val := fun _ => rfl
  refine ⟨e, he, ?_⟩
  intro x y
  rw [he x, he y]
  simpa only [map_sub, Pi.sub_apply] using hG (x.val - y.val)
