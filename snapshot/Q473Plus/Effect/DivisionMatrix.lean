import Q473Plus.Effect.GroundDegree
namespace Q473Plus.Effect.RankTables

theorem automorphism_matrix {G : Type} [AddCommGroup G] {m N : ℕ} [NeZero N]
    (b : G ≃+ (Fin m → ZMod N)) :
    ∃ f : (G ≃+ G) → Fin m → Fin m → ZMod N, Function.Injective f := by
  let e : Fin m → G := fun i => b.symm (Pi.single i 1)
  refine ⟨fun a i => b (a (e i)), ?_⟩
  intro a c h
  have he : ∀ i, a (e i) = c (e i) := fun i => b.injective (congrFun h i)
  ext x
  have hx : x = ∑ i : Fin m, (b x i).val • e i := by
    apply b.injective
    ext j
    simp only [map_sum, Finset.sum_apply, e, map_nsmul, AddEquiv.apply_symm_apply, Pi.smul_apply, Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · simp [nsmul_eq_mul]
    · intro i _ hij
      simp [Ne.symm hij]
    · simp
  rw [hx, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_nsmul, map_nsmul, he]
end Q473Plus.Effect.RankTables
