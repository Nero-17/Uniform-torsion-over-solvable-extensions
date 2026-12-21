import TateMarkingNative09

namespace Q473Plus.Lie.Grid.Model

variable {G V A : Type*} [Group G] [AddCommGroup V] [Module ℤ_[3] V] [AddCommGroup A]
    {d : ℕ}

theorem tate_shift_marking_native12
    (b : Module.Basis (Fin d) ℤ_[3] V)
    (τ : G →* (Matrix (Fin d) (Fin d) ℤ_[3])ˣ)
    (σ : G → V → V)
    (basis : ∀ g j i, (τ g).val i j = b.repr (σ g (b j)) i)
    (π : ℕ → V →+ A)
    (step : ∀ v n, (3 : ℕ) • π (n+1) v = π n v)
    (sep : ∀ v w, (∀ n, π n v = π n w) → v = w)
    (lift : ∀ x : ℕ → A, (∀ n, (3 : ℕ)^(n+1) • x n = 0) →
      (∀ n, (3 : ℕ) • x (n+1) = x n) → ∃ w, ∀ n, π n w = x n)
    (ρ : G → A → A) (project : ∀ g v, π 0 (σ g v) = ρ g (π 0 v))
    (T : AddSubgroup A) (torsion : ∀ v, π 0 v ∈ T)
    (f : (Fin d → ZMod 3) ≃ ↥T)
    (g : G) (fin : IsOfFinOrder g) (fixed : ∀ x, ρ g (f x).val = (f x).val) :
    τ g = 1 := by
  have ker (v : V) (hv : π 0 v = 0) : ∃ w, v = (3 : ℤ_[3]) • w := by
    have level (n : ℕ) : (3 : ℕ)^(n+1) • π (n+1) v = 0 := by
      induction n with
      | zero => rw [pow_one, step, hv]
      | succ n ih =>
        rw [pow_succ, mul_smul, step]
        exact ih
    obtain ⟨w,hw⟩ := lift (fun n => π (n+1) v) level (fun n => step v (n+1))
    refine ⟨w, sep _ _ ?_⟩
    intro n
    rw [show (3 : ℤ_[3]) • w = (3 : ℕ) • w by
          simpa using Nat.cast_smul_eq_nsmul ℤ_[3] 3 w, map_nsmul, hw, step]
  let q : V →+ ↥T := (π 0).codRestrict T torsion
  have hker (x : V) (hx : q x = 0) : ∃ w, x = (3 : ℤ_[3]) • w :=
    ker x (congrArg Subtype.val hx)
  have project_mem (h : G) (v : V) : ρ h (q v).val ∈ T := by
    change ρ h (π 0 v) ∈ T
    rw [← project]
    exact torsion _
  classical
  let act : G → ↥T → ↥T := fun h z =>
    if hz : ρ h z.val ∈ T then ⟨ρ h z.val,hz⟩ else z
  have act_project (h : G) (v : V) : q (σ h v) = act h (q v) := by
    dsimp only [act]
    rw [dif_pos (project_mem h v)]
    exact Subtype.ext (project h v)
  refine tate_marking_native09 b τ σ basis q hker act act_project f g fin ?_
  intro x
  have hz : ρ g (f x).val ∈ T := by rw [fixed]; exact (f x).property
  dsimp only [act]
  rw [dif_pos hz]
  exact Subtype.ext (fixed x)

end Q473Plus.Lie.Grid.Model
