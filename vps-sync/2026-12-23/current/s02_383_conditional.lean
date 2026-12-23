import Mathlib
namespace Q473Plus.Recursion383
open Filter Topology
variable {R M J T : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [TopologicalSpace M]

inductive Word (comm : T → M) (prod : M → M → M) : M → Prop
  | one : Word comm prod 0
  | gen (t : T) : Word comm prod (comm t)
  | inv {x} : Word comm prod x → Word comm prod (-x)
  | mul {x y} : Word comm prod x → Word comm prod y → Word comm prod (prod x y)

theorem eventual_recursion [Finite J] (I : Ideal R) (rad : I ≤ Ring.jacobson R)
    (d : ℕ → J → ℤ) (deep : ∀ i, Tendsto (fun h => d h i) atTop atTop)
    (c C C' : ℤ) (F : J → ℤ → AddSubgroup M) (anti : ∀ i, Antitone (F i))
    (B : ℕ → Submodule R M) (fg : ∀ h, (B h).FG)
    (closed : ∀ h, IsClosed (B h : Set M))
    (ball : ∀ h x, (∀ i, x ∈ F i (2*d h i+c+1)) → x ∈ I • B h)
    (br comm : ℕ → T → M) (prod : ℕ → M → M → M)
    (span : ∀ h, Submodule.span R (Set.range (br h)) = B h)
    (err : ∀ h t i, comm h t - br h t ∈ F i (3*d h i-C))
    (mulerr : ∀ h x y, x ∈ B h → y ∈ B h →
      ∀ i, prod h x y - (x+y) ∈ F i (4*d h i-C')) :
    ∀ᶠ h in atTop,
      Submodule.span R (closure {x | Word (comm h) (prod h) x}) = B h ∧
      (∀ t, comm h t - br h t ∈ I • B h) ∧
      (∀ x y, x ∈ B h → y ∈ B h → prod h x y - (x+y) ∈ I • B h) := by
  have bounds : ∀ᶠ h in atTop, ∀ i, max 0 (max (c+C+1) (c+C'+1)) ≤ d h i :=
    eventually_all.mpr fun i => (deep i).eventually (eventually_ge_atTop _)
  filter_upwards [bounds] with h hh
  have e (t : T) : comm h t - br h t ∈ I • B h := by
    apply ball
    intro i
    exact anti i (show 2*d h i+c+1 ≤ 3*d h i-C by have := hh i; omega) (err h t i)
  have p (x y : M) (hx : x ∈ B h) (hy : y ∈ B h) :
      prod h x y - (x+y) ∈ I • B h := by
    apply ball
    intro i
    exact anti i (show 2*d h i+c+1 ≤ 4*d h i-C' by have := hh i; omega)
      (mulerr h x y hx hy i)
  have incl : I • B h ≤ B h := Submodule.smul_le_right
  refine ⟨le_antisymm ?_ ?_,e,p⟩
  · apply Submodule.span_le.mpr
    apply closure_minimal _ (closed h)
    intro x hx
    change Word (comm h) (prod h) x at hx
    change x ∈ B h
    induction hx with
    | one => exact (B h).zero_mem
    | gen t =>
      have hb : br h t ∈ B h := by
        rw [← span h]
        exact Submodule.subset_span (Set.mem_range_self t)
      simpa only [sub_add_cancel] using (B h).add_mem (incl (e t)) hb
    | inv _ ih => exact (B h).neg_mem ih
    | mul _ _ hx hy =>
      simpa only [sub_add_cancel] using
        (B h).add_mem (incl (p _ _ hx hy)) ((B h).add_mem hx hy)
  · apply Submodule.le_of_le_smul_of_le_jacobson (fg h) rad
    refine le_trans (span h).ge (Submodule.span_le.mpr ?_)
    rintro _ ⟨t,rfl⟩
    apply Submodule.mem_sup.mpr
    refine ⟨comm h t, Submodule.subset_span (subset_closure (Word.gen t)),
      -(comm h t - br h t), (I • B h).neg_mem (e t), ?_⟩
    abel

#print axioms eventual_recursion
end Q473Plus.Recursion383