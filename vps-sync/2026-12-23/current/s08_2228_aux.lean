import Mathlib

namespace Q473.ExpLine2228

variable {A G R : Type*} [NormedAddCommGroup A] [CompleteSpace A]
    [Group G] [Group R]

/-- G is the depth-two group. P consists of operators preserving the
common line, D is the depth-n lattice and S is the line stabilizer.
The analytic inputs are estimates on individual divided powers. -/
theorem lift (U S : Subgroup G) (red : G →* R) (mat : G → A)
    (P D : AddSubgroup A) (hp : IsClosed (P : Set A)) (hd : IsClosed (D : Set A))
    (stable : ∀ g, mat g ∈ P → g ∈ S)
    (reduce : ∀ g h, mat g - mat h ∈ D → red g = red h)
    (n : ℕ) (hn : 2 ≤ n) (old new : U → ℕ → A)
    (oldExp : ∀ x : U, HasSum (old x) (mat x.val))
    (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1)
    (estimate : ∀ x i, ‖new x i‖ ≤ q ^ i)
    (line : ∀ x i, new x i ∈ P)
    (diff : ∀ x i, new x i - old x i ∈ D)
    (realize : ∀ x a, HasSum (new x) a → a - mat x.val ∈ D →
      2 ≤ n → ∃ g, mat g = a) :
    ∃ f : U → G, (∀ x, HasSum (new x) (mat (f x)) ∧ red (f x) = red x.val) ∧
      Subgroup.closure (Set.range f) ≤ S ∧
      (Subgroup.closure (Set.range f)).map red = U.map red := by
  have oneLift (x : U) : ∃ g : G, HasSum (new x) (mat g) ∧
      red g = red x.val ∧ g ∈ S := by
    have hs : Summable (new x) :=
      Summable.of_norm_bounded (summable_geometric_of_lt_one hq hq') (estimate x)
    have hP : (∑' i, new x i) ∈ P :=
      hp.mem_of_tendsto hs.hasSum (Filter.Eventually.of_forall fun t =>
        P.sum_mem fun i _ => line x i)
    have hD : (∑' i, new x i) - mat x.val ∈ D :=
      hd.mem_of_tendsto (hs.hasSum.sub (oldExp x)) (Filter.Eventually.of_forall fun t =>
        D.sum_mem fun i _ => diff x i)
    obtain ⟨g, hg⟩ := realize x _ hs.hasSum hD hn
    exact ⟨g, (by rw [hg]; exact hs.hasSum), reduce g x.val (by rw [hg]; exact hD),
      stable g (by rw [hg]; exact hP)⟩
  choose f hf using oneLift
  refine ⟨f, fun x => ⟨(hf x).1, (hf x).2.1⟩, ?_, le_antisymm ?_ ?_⟩
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x, rfl⟩
    exact (hf x).2.2
  · apply Subgroup.map_le_iff_le_comap.mpr
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x, rfl⟩
    exact ⟨x.val, x.property, (hf x).2.1.symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨f ⟨x, hx⟩, Subgroup.subset_closure (show f ⟨x, hx⟩ ∈ Set.range f from ⟨⟨x, hx⟩, rfl⟩),
      (hf ⟨x, hx⟩).2.1⟩

end Q473.ExpLine2228
