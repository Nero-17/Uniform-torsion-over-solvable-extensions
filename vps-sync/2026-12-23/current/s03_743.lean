import Mathlib

open Filter Polynomial
namespace Q473.CE74.Sextic743

abbrev Coeff := Fin 6 → ℤ

noncomputable def sextic (a : Coeff) : Polynomial ℤ :=
  X ^ 6 + ∑ i : Fin 6, C (a i) * X ^ (i.val)

noncomputable def box (n : ℕ) : Finset Coeff := by
  classical
  exact (Fintype.piFinset (fun _ : Fin 6 => Finset.Icc (-(n : ℤ)) (n : ℤ))).filter
    (fun a => Squarefree (sextic a))

noncomputable def ratio (p : Coeff → Prop) (n : ℕ) : ℝ := by
  classical
  exact ((box n).filter p).card / ((box n).card : ℝ)

/-- The external density theorem is stated relative to the allowed
ambient subgroup. The two restrictions are reduction mod two in the
permutation image and multiplier in the cyclotomic image. -/
theorem fixed_jacobian {J G H U A : Type} [Group G]
    (jac : Coeff → J) (image : J → Subgroup G)
    (allowed : Subgroup G) (red : G → H) (mult : G → U)
    (perm : Equiv.Perm (Fin 6) → H) (cycl : A → U)
    (symplectic : Function.Surjective perm)
    (cyclotomic : Function.Surjective cycl)
    (description : ∀ g, g ∈ allowed ↔ red g ∈ Set.range perm ∧ mult g ∈ Set.range cycl)
    (lstx : Tendsto (ratio (fun a => (image (jac a)).relIndex allowed = 2))
      atTop (nhds 1)) :
    Tendsto (ratio (fun a => (image (jac a)).index = 2)) atTop (nhds 1) ∧
      ∃ a : Coeff, Squarefree (sextic a) ∧ (image (jac a)).index = 2 := by
  classical
  have htop : allowed = ⊤ := by
    apply top_unique
    intro g _
    exact (description g).mpr ⟨symplectic (red g), cyclotomic (mult g)⟩
  have hd : Tendsto (ratio (fun a => (image (jac a)).index = 2)) atTop (nhds 1) := by
    simpa [htop] using lstx
  refine ⟨hd, ?_⟩
  obtain ⟨n, hn⟩ := (hd.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists
  let p : Coeff → Prop := fun a => (image (jac a)).index = 2
  have extract (d : DecidablePred p)
      (h : 0 < ((@Finset.filter Coeff p d (box n)).card : ℝ) / ((box n).card : ℝ)) :
      ∃ a : Coeff, Squarefree (sextic a) ∧ p a := by
    letI : DecidablePred p := d
    have hne : ((box n).filter p).Nonempty := by
      by_contra he
      have hz := Finset.not_nonempty_iff_eq_empty.mp he
      rw [hz, Finset.card_empty, Nat.cast_zero, zero_div] at h
      exact (lt_irrefl _ h)
    obtain ⟨a, ha⟩ := hne
    obtain ⟨hb, hp⟩ := Finset.mem_filter.mp ha
    unfold box at hb
    exact ⟨a, (Finset.mem_filter.mp hb).2, hp⟩
  change 0 < ratio p n at hn
  unfold ratio at hn
  exact extract _ hn

end Q473.CE74.Sextic743
#print axioms Q473.CE74.Sextic743.fixed_jacobian
