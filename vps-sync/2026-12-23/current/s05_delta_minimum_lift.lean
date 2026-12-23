import s05_span_conditional
import s05_last_faithful_start
import s05_delta_order_trace

open Module Matrix InnerProductSpace
open scoped RealInnerProductSpace
namespace Q473.CE74

open Span1349

theorem delta_minimum_lift {m n : ℕ} {P : ℝ} (hm : 1 ≤ m) (hp : 1 ≤ P)
    {E V : Type*} [Ring E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hd : finrank ℝ V = n)
    (b : Basis (Fin n) ℤ E) (adj : E ≃ₗ[ℤ] E)
    (A : E →+* Matrix (Fin (2*m)) (Fin (2*m)) ℤ) (hA : Function.Injective A)
    (R : E →+* Matrix (Fin (2*m)) (Fin (2*m)) ℝ) (faithful : Function.Injective R)
    (U Q : Matrix (Fin (2*m)) (Fin (2*m)) ℝ) (inv : Q * U = 1)
    (basis : ∀ x, R x = U * (A x).map (Int.cast : ℤ → ℝ) * Q)
    (orth : ∀ x, R (adj x) = (R x)ᵀ)
    (f : E →ₗ[ℤ] V) (pair : ∀ x y, ⟪f x, f y⟫ = trace (R (adj x) * R y))
    (L : ℕ → ℝ) (hfirst : Minimum (Set.range f) 1 (L 1))
    (hlast : Minimum (Set.range f) n (L n))
    (nogap : ¬ ∃ i : ℕ, 1 ≤ i ∧ i < n ∧
      P^2 * max (L i) (Real.sqrt (2 * (m : ℝ))) < L (i+1)) :
    IsLeast {r : ℝ | ∃ x : E, x ≠ 0 ∧ ‖f x‖ = r} (L 1) ∧
    (∃ w : Fin n → E, LinearIndependent ℤ w ∧ ∀ i, ‖f (w i)‖ ≤ L n) ∧
    1 ≤ n ∧ n ≤ 4*m^2 ∧ L 1 ≤ Real.sqrt (2 * (m : ℝ)) ∧
    (∀ j, 1 ≤ j → j ≤ n →
      L j ≤ Real.sqrt (2 * (m : ℝ)) * P ^ (2 * (j - 1))) ∧
    L n ≤ Real.sqrt (2 * (m : ℝ)) * P ^ (2 * (4 * m ^ 2 - 1)) ∧
    (let D : Matrix (Fin n) (Fin n) ℤ := fun i j => trace (A (b i) * A (b j));
     (↑|D.det| : ℝ) ≤ (2 * (m : ℝ) * P ^ (4 * (4*m^2-1))) ^ (4*m^2)) := by

  classical
  have extract (j : ℕ) (hj : Minimum (Set.range f) j (L j)) :
      ∃ w : Fin j → E, LinearIndependent ℤ w ∧ ∀ i, ‖f (w i)‖ ≤ L j := by
    let T := {v : V | v ∈ Set.range f ∧ ‖v‖ ≤ L j}
    obtain ⟨s, sub, sp, li⟩ := exists_linearIndependent ℝ T
    letI : Finite s := li.finite
    letI : Fintype s := Fintype.ofFinite s
    have hc : Fintype.card (Fin j) ≤ Fintype.card s := by
      rw [Fintype.card_fin, ← finrank_span_eq_card li, Subtype.range_coe, sp]
      exact hj.1
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    have hx (i : Fin j) : ∃ x, f x = (e i).val := (sub (e i).property).1
    choose w hw using hx
    have hli : LinearIndependent ℝ (f ∘ w) := by
      have he : f ∘ w = (fun v : s => v.val) ∘ e := funext hw
      rw [he]
      exact li.comp e e.injective
    refine ⟨w, LinearIndependent.of_comp f (hli.restrict_scalars' ℤ), ?_⟩
    intro i
    rw [hw]
    exact (sub (e i).property).2
  obtain ⟨_, pos, unit⟩ := Q473Plus.Norm1312.tracePair m adj A R faithful U Q inv basis orth
  have lower (x : E) (hx : x ≠ 0) : L 1 ≤ ‖f x‖ := by
    have nz : f x ≠ 0 := by
      intro hz
      have h := pos x hx
      rw [← pair, hz, inner_zero_left] at h
      exact lt_irrefl _ h
    apply hfirst.2
    change 0 < finrank ℝ (short (Set.range f) ‖f x‖)
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    exact ⟨⟨f x, Submodule.subset_span ⟨Set.mem_range_self x, le_rfl⟩⟩,
      fun h => nz (congrArg Subtype.val h)⟩
  have first : IsLeast {r : ℝ | ∃ x : E, x ≠ 0 ∧ ‖f x‖ = r} (L 1) := by
    obtain ⟨w, hw, hs⟩ := extract 1 hfirst
    refine ⟨⟨w 0, hw.ne_zero 0, le_antisymm (hs 0) (lower _ (hw.ne_zero 0))⟩, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    exact lower x hx
  have attained := extract n hlast
  obtain ⟨hn, rankBound, start, allj, last⟩ :=
    faithful_start hm hp b adj A hA R faithful U Q inv basis orth f pair L first nogap
  have un : ‖f 1‖ = Real.sqrt (2 * (m : ℝ)) := by
    rw [← unit, ← pair, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨first, attained, hn, rankBound, start, allj, last, ?_⟩
  refine delta_order_trace hm hn rankBound hp hd b adj A R faithful U Q inv basis orth
    f pair L (start.trans_eq un.symm) ?_ attained
  intro i hi hin
  exact le_of_not_gt fun h => nogap ⟨i, hi, hin, h⟩

end Q473.CE74
