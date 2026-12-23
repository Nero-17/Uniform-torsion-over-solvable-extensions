import s05_primitive_basis_coordinates

namespace Q473.CE74.Primitive1349
open Module

private theorem clear_relations {r n : ℕ} (v : Fin n → Fin r → ℚ)
    (hv : LinearIndependent ℤ v) : LinearIndependent ℚ v := by
  apply Fintype.linearIndependent_iff.mpr
  intro x hx k
  let d := ∏ j, (x j).den
  have hd : 0 < d := Finset.prod_pos fun j _ => Rat.den_pos _
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have aux (j : Fin n) : ∃ z : ℤ, (d : ℚ) * x j = (z : ℚ) := by
    obtain ⟨m, hm⟩ : (x j).den ∣ d :=
      Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ j)
    refine ⟨(m : ℤ) * (x j).num, ?_⟩
    have he := (div_eq_iff (by exact_mod_cast (x j).den_ne_zero :
      ((x j).den : ℚ) ≠ 0)).mp (Rat.num_div_den (x j))
    rw [hm]
    push_cast
    rw [he]
    ring
  choose z hz using aux
  have zero : ∑ j, z j • v j = 0 := by
    calc
      _ = ∑ j, ((d : ℚ) * x j) • v j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hz j, Int.cast_smul_eq_zsmul]
      _ = (d : ℚ) • ∑ j, x j • v j := by simp only [Finset.smul_sum, smul_smul]
      _ = 0 := by rw [hx, smul_zero]
  have h := Fintype.linearIndependent_iff.mp hv z zero k
  exact (mul_eq_zero.mp ((hz k).trans (by rw [h, Int.cast_zero]))).resolve_left hd'

theorem intersection_integral_basis {E : Type} [AddCommGroup E] {r i : ℕ}
    (B : Basis (Fin r) ℤ E) (A : Set (Fin r → ℚ))
    (hA : A ⊆ Set.range (rationalCoordinates B))
    (hd : finrank ℚ (Submodule.span ℚ A) = i) :
    let S := Submodule.span ℚ A
    let O := (S.restrictScalars ℤ).comap (rationalCoordinates B)
    ∃ b : Basis (Fin i) ℤ O,
      LinearIndependent ℚ (fun j => rationalCoordinates B (b j : E)) ∧
      Submodule.span ℚ (Set.range fun j => rationalCoordinates B (b j : E)) = S := by
  classical
  let S := Submodule.span ℚ A
  let O := (S.restrictScalars ℤ).comap (rationalCoordinates B)
  let f := (rationalCoordinates B).comp O.subtype
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply B.repr.injective
    ext j
    have he := congrFun h j
    change (B.repr (x : E) j : ℚ) = (B.repr (y : E) j : ℚ) at he
    exact_mod_cast he
  letI : Module.Finite ℤ E := Module.Finite.of_basis B
  letI : Module.Free ℤ E := Module.Free.of_basis B
  obtain ⟨n,b⟩ : Σ n : ℕ, Basis (Fin n) ℤ O := Module.basisOfFiniteTypeTorsionFree'
  let v := fun j => f (b j)
  have li : LinearIndependent ℚ v :=
    clear_relations v (b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hf))
  have span : Submodule.span ℚ (Set.range v) = S := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact (b j).property
    · apply Submodule.span_le.mpr
      intro y hy
      obtain ⟨x, rfl⟩ := hA hy
      let T := ((Submodule.span ℚ (Set.range v)).restrictScalars ℤ).comap f
      have ht : Submodule.span ℤ (Set.range b) ≤ T := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j, rfl⟩
        change f (b j) ∈ Submodule.span ℚ (Set.range v)
        exact Submodule.subset_span ⟨j, rfl⟩
      rw [b.span_eq] at ht
      let u : O := ⟨x, show rationalCoordinates B x ∈ S from Submodule.subset_span hy⟩
      exact ht (show u ∈ (⊤ : Submodule ℤ O) from trivial)
  have hn : n = i := by
    have h := finrank_span_eq_card li
    rw [span, Fintype.card_fin] at h
    exact h.symm.trans hd
  rw [← hn]
  exact ⟨b, li, span⟩

end Q473.CE74.Primitive1349
