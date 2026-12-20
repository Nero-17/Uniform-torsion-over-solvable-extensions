import Q473TateActual6

namespace Q473Plus.Cad.LevelThree
open TateFrame
variable {g : ℕ} {T : Type*} [AddCommGroup T] [Module (ZMod 3) T] {Γ : Type*} [Group Γ]

theorem markingRecover6 {K A L : Type*} [Field K] [Infinite K]
    [CommRing A] [Field L] [Algebra K A] [Algebra K L] [MulAction Γ L]
    (ρ : Γ →* (T ≃ₗ[ZMod 3] T))
    (e : Marking g T → (A →ₐ[K] L)) (he : Function.Injective e)
    (action : ∀ σ m a, e (conjugate ρ σ m) a = σ • e m a)
    (m : Marking g T) :
    letI : MulAction (Change g) (Marking g T) := frameAction
    letI := geometricAction ρ g
    ∃ f : Coordinates (Marking g T) L, (∀ σ : Γ, σ • f = f) ∧
      (∀ a : Change g, (∀ i : Change g,
        f.val (reframe (i * a) m) = f.val (reframe i m)) → a = 1) ∧
      (∃ s : ∀ n : Marking g T, {w : Change g → L // Fiber6.orbit n w =
          Fiber6.orbit m (fun i : Change g => f.val (reframe i m))},
        ∀ σ : Γ, ∃! a : Change g,
          reframe a m = conjugate ρ σ m ∧
          (∀ i : Change g, (s m).val (i * a) = σ • (s m).val i) ∧
          (∀ t : T, ρ σ t = m (a.symm (m.symm t)))) := by
  letI : MulAction (Change g) (Marking g T) := frameAction
  letI : MulAction Γ (Marking g T) := geometricAction ρ g
  obtain ⟨f, fixed, reg, s, ⟨gal, shift⟩, _⟩ := markingSectionActual6 ρ e he action m
  refine ⟨f, fixed, reg, s, ?_⟩
  intro σ
  obtain ⟨a, ha, uniq⟩ := levelThreeUniqueChange m (conjugate ρ σ m)
  refine ⟨a, ⟨ha, ?_, ?_⟩, fun b hb => uniq b hb.1⟩
  · intro i
    exact (shift a m i).symm.trans ((congrArg (fun n : Marking g T => (s n).val i) ha).trans (gal σ m i))
  · intro t
    have h := congrArg (fun u : Marking g T => u (m.symm t)) ha.symm
    change ρ σ (m (m.symm t)) = m (a.symm (m.symm t)) at h
    rw [m.apply_symm_apply] at h
    exact h

end Q473Plus.Cad.LevelThree

