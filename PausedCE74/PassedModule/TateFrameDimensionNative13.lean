import TateShiftMarkingNative12
import TateFixedDimensionNative09

namespace Q473Plus.Lie.Grid.Model

variable {G V A : Type*} [Group G] [AddCommGroup V] [Module ℤ_[3] V] [AddCommGroup A]
    {d : ℕ}

theorem tate_frame_dimension_native13
    (b : Module.Basis (Fin d) ℤ_[3] V)
    (τ : G →* (Matrix (Fin d) (Fin d) ℤ_[3])ˣ)
    (σ : G → V →ₗ[ℤ_[3]] V)
    (basis : ∀ g j i, (τ g).val i j = b.repr (σ g (b j)) i)
    (π : ℕ → V →+ A)
    (step : ∀ v n, (3 : ℕ) • π (n+1) v = π n v)
    (sep : ∀ v w, (∀ n, π n v = π n w) → v = w)
    (lift : ∀ x : ℕ → A, (∀ n, (3 : ℕ)^(n+1) • x n = 0) →
      (∀ n, (3 : ℕ) • x (n+1) = x n) → ∃ w, ∀ n, π n w = x n)
    (ρ : G → AddMonoid.End A)
    (project : ∀ h n v, π n (σ h v) = ρ h (π n v))
    (T : ℕ → AddSubgroup A) (tors : ∀ n x, x ∈ T n ↔ (3^n : ℕ) • x = 0)
    (torsion : ∀ v, π 0 v ∈ T 1)
    (onto : ∀ n (x : T (n+1)), ∃ v, π n v = x.val)
    (f : (Fin d → ZMod 3) ≃ ↥(T 1))
    (g : G) (fin : IsOfFinOrder g) (fixed : ∀ x, ρ g (f x).val = (f x).val)
    (B : AddSubgroup A)
    [Finite (↥(ρ g - 1).ker ⧸ B.comap (ρ g - 1).ker.subtype)]
    [∀ n, Fintype ↥(T n)] [∀ n, Fintype ↥(T n ⊓ B)]
    {a r : ℕ} (size : ∀ n, Fintype.card ↥(T n) = 3^(2*a*n))
    (small : ∀ n, Fintype.card ↥(T n ⊓ B) = 3^(2*r*n)) : a ≤ r := by
  have hg := tate_shift_marking_native12 b τ (fun h v => σ h v) basis π step sep lift
    (fun h x => ρ h x) (fun h => project h 0) (T 1) torsion f g fin fixed
  have hid : σ g = LinearMap.id := by
    apply b.ext
    intro j
    apply b.repr.injective
    apply Finsupp.ext
    intro i
    change b.repr (σ g (b j)) i = b.repr (b j) i
    rw [← basis g j i, hg]
    simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]
  have level (n : ℕ) (v : V) : π n v ∈ T (n+1) := by
    apply (tors _ _).mpr
    induction n with
    | zero => exact (tors 1 _).mp (torsion v)
    | succ n ih =>
      rw [pow_succ, mul_smul, step]
      exact ih
  let q : ∀ n, V → ↥(T n)
    | 0 => fun _ => 0
    | n+1 => fun v => ⟨π n v, level n v⟩
  have full (n : ℕ) : Function.Surjective (q n) := by
    intro x
    cases n with
    | zero =>
      refine ⟨0, Subtype.ext ?_⟩
      change (0 : A) = x.val
      simpa using ((tors 0 _).mp x.property).symm
    | succ n =>
      obtain ⟨v,hv⟩ := onto n x
      exact ⟨v, Subtype.ext hv⟩
  have equiv (n : ℕ) (v : V) : (q n (σ g v)).val = ρ g (q n v).val := by
    cases n with
    | zero => exact (map_zero (ρ g)).symm
    | succ n => exact project g n v
  exact tate_fixed_dimension_native09 (ρ g) T q full (σ g) equiv
    (fun v => DFunLike.congr_fun hid v) B (B.comap (ρ g - 1).ker.subtype)
    (fun _ hx => hx) size small

end Q473Plus.Lie.Grid.Model
