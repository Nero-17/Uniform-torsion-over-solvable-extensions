import ReductionThree99

namespace Q473Plus.Lie.Grid.Model
open Matrix
variable {G V A : Type*} [Group G] [AddCommGroup V] [Module ℤ_[3] V] [AddCommGroup A]
    {d : ℕ}

theorem tate_marking_native09
    (b : Module.Basis (Fin d) ℤ_[3] V)
    (τ : G →* (Matrix (Fin d) (Fin d) ℤ_[3])ˣ)
    (σ : G → V → V)
    (basis : ∀ g j i, (τ g).val i j = b.repr (σ g (b j)) i)
    (π : V →+ A) (ker : ∀ v, π v = 0 → ∃ w, v = (3 : ℤ_[3]) • w)
    (ρ : G → A → A) (project : ∀ g v, π (σ g v) = ρ g (π v))
    (f : (Fin d → ZMod 3) ≃ A)
    (g : G) (fin : IsOfFinOrder g) (fixed : ∀ x, ρ g (f x) = f x) :
    τ g = 1 := by
  apply finite_reduction_three99 τ g fin
  apply Matrix.ext
  intro i j
  obtain ⟨x,hx⟩ := f.surjective (π (b j))
  have hz : π (σ g (b j) - b j) = 0 := by
    rw [map_sub, project, ← hx, fixed, sub_self]
  obtain ⟨w,hw⟩ := ker _ hz
  have he := congrArg (fun v => b.repr v i) (sub_eq_iff_eq_add.mp hw)
  have entry : (τ g).val i j =
      3 * b.repr w i + (1 : Matrix (Fin d) (Fin d) ℤ_[3]) i j := by
    rw [basis]
    simpa [Matrix.one_apply, Finsupp.single_apply, eq_comm] using he
  let r := PadicInt.toZModPow (p := 3) 1
  have zero : r 3 = 0 := by
    change PadicInt.toZModPow (p := 3) 1 3 = 0
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    simp
  change r ((τ g).val i j) = _
  rw [entry, map_add, map_mul, zero, zero_mul, zero_add]
  exact congrArg (fun M : Matrix (Fin d) (Fin d) (ZMod (3^1)) => M i j)
    (map_one r.mapMatrix)

end Q473Plus.Lie.Grid.Model
