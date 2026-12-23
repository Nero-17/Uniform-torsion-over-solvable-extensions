import s03_828a_mixed_units

namespace Q473.Mixed828
noncomputable section
open QuadraticAlgebra

variable {p : ℕ} [Fact p.Prime]
variable (D : ℤ_[p])
local notation "O₀" => QuadraticAlgebra ℤ_[p] D 0

def form828 (h e f d : ℤ_[p]) : M O₀ :=
  !![(algebraMap ℤ_[p] O₀) h + omega * (algebraMap ℤ_[p] O₀) d, (algebraMap ℤ_[p] O₀) e; (algebraMap ℤ_[p] O₀) f, -(algebraMap ℤ_[p] O₀) h + omega * (algebraMap ℤ_[p] O₀) d]

private theorem scalar828 (c : ℤ_[p]) (x : O₀) : c • x = (algebraMap ℤ_[p] O₀) c * x :=
  Algebra.smul_def c x

def coords828 : (Fin 4 → ℤ_[p]) →ₗ[ℤ_[p]] M O₀ where
  toFun v := form828 D (v 0) (v 1) (v 2) (v 3)
  map_add' u v := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [form828] <;> ring
  map_smul' c v := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [form828, scalar828 D, smul_eq_mul] <;> ring

def mixed828 (t a b : ℤ_[p]) (X Y : M ℤ_[p]) : M O₀ :=
  let z := (algebraMap ℤ_[p] O₀) a + (algebraMap ℤ_[p] O₀) b * omega
  let U := X.map (algebraMap ℤ_[p] O₀)
  let V := ((algebraMap ℤ_[p] O₀) t) • (Y.map (algebraMap ℤ_[p] O₀))
  (z • U) * V - V * (star z • U)

def actual828 (t a b : ℤ_[p]) : Set (M O₀) :=
  {mixed828 D t a b H H, mixed828 D t a b H E,
   mixed828 D t a b H F, mixed828 D t a b E F}

set_option maxHeartbeats 2000000 in
theorem image828 (t a b : ℤ_[p]) :
    coords828 D '' generators t a b = actual828 D t a b := by
  have hs : star ((algebraMap ℤ_[p] O₀) a + (algebraMap ℤ_[p] O₀) b * omega) = (algebraMap ℤ_[p] O₀) a - (algebraMap ℤ_[p] O₀) b * omega := by
    apply QuadraticAlgebra.ext <;> simp <;> ring
  have hPairs :
      coords828 D (pair t a b H H) = mixed828 D t a b H H ∧
      coords828 D (pair t a b H E) = mixed828 D t a b H E ∧
      coords828 D (pair t a b H F) = mixed828 D t a b H F ∧
      coords828 D (pair t a b E F) = mixed828 D t a b E F := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      simp only [mixed828, hs]
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [coords828, form828, pair, H, E, F, Matrix.trace, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] <;>
        simp only [scalar828 D] <;> ring
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hPairs
  simp only [generators, actual828, Set.image_insert_eq, Set.image_singleton,
    h₁, h₂, h₃, h₄]

theorem matrix_span828 (L : ℕ) (a b : ℤ_[p])
    (h2 : IsUnit (2 : ℤ_[p])) (ha : IsUnit a) (hb : IsUnit b) :
    (Submodule.span ℤ_[p] (actual828 D ((p : ℤ_[p])^L) a b) : Set (M O₀)) =
      {B | ∃ h e f d : ℤ_[p], ((p : ℤ_[p])^L) • form828 D h e f d = B} := by
  let t := (p : ℤ_[p])^L
  rw [← image828, ← Submodule.map_span]
  apply Set.ext
  intro B
  change (∃ v ∈ (Submodule.span ℤ_[p] (generators t a b) : Set (Fin 4 → ℤ_[p])),
    coords828 D v = B) ↔ ∃ h e f d : ℤ_[p], t • form828 D h e f d = B
  rw [span_eq t a b h2 ha hb]
  constructor
  · rintro ⟨_, ⟨v,rfl⟩,rfl⟩
    exact ⟨v 0, v 1, v 2, v 3, (map_smul (coords828 D) t v).symm⟩
  · rintro ⟨h,e,f,d,rfl⟩
    refine ⟨t • ![h,e,f,d], ⟨_,rfl⟩, ?_⟩
    rw [map_smul]
    rfl

end
end Q473.Mixed828
