import Mathlib

namespace Q473.Mixed828
variable {A : Type*} [CommRing A]
abbrev M (A : Type*) := Matrix (Fin 2) (Fin 2) A

def H : M A := !![1, 0; 0, -1]
def E : M A := !![0, 1; 0, 0]
def F : M A := !![0, 0; 1, 0]

def pair (t a b : A) (X Y : M A) : Fin 4 → A :=
  let Z := X * Y - Y * X
  t • ![a * Z 0 0, a * Z 0 1, a * Z 1 0, b * Matrix.trace (X * Y)]

theorem explicit_combination (t a b d e : A)
    (hd : 2 * a * d = 1) (he : 2 * b * e = 1) (v : Fin 4 → A) :
    (v 3 * e - v 0 * d) • pair t a b H H +
    (v 1 * d) • pair t a b H E +
    (-(v 2 * d)) • pair t a b H F +
    (2 * v 0 * d) • pair t a b E F = t • v := by
  funext i
  calc
    _ = t * v i * (![2 * a * d, 2 * a * d, 2 * a * d, 2 * b * e] i) := by
      fin_cases i <;>
        simp [pair, H, E, F, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    _ = _ := by fin_cases i <;> simp [hd, he]

def generators (t a b : A) : Set (Fin 4 → A) :=
  {pair t a b H H, pair t a b H E, pair t a b H F, pair t a b E F}

theorem span_eq (t a b : A) (h2 : IsUnit (2 : A)) (ha : IsUnit a) (hb : IsUnit b) :
    (Submodule.span A (generators t a b) : Set (Fin 4 → A)) =
      Set.range (fun v : Fin 4 → A => t • v) := by
  ext v
  constructor
  · intro hv
    change v ∈ Submodule.span A (generators t a b) at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      simp only [generators, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    | zero => exact ⟨0, smul_zero t⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨w, rfl⟩ := hy
      exact ⟨u + w, smul_add t u w⟩
    | smul r x _ hx =>
      obtain ⟨u, rfl⟩ := hx
      exact ⟨r • u, smul_comm t r u⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨d, hd⟩ := (h2.mul ha).exists_right_inv
    obtain ⟨e, he⟩ := (h2.mul hb).exists_right_inv
    change t • u ∈ Submodule.span A (generators t a b)
    rw [← explicit_combination t a b d e hd he u]
    let S := Submodule.span A (generators t a b)
    refine S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ ?_) (S.smul_mem _ ?_))
      (S.smul_mem _ ?_)) (S.smul_mem _ ?_)
    all_goals apply Submodule.subset_span; simp [generators]

end Q473.Mixed828
