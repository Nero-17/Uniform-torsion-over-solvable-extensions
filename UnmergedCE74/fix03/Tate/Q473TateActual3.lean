import Q473TateFrameAction
import Q473TateDescent3

namespace Q473Plus.Cad.LevelThree
open TateFrame

variable {g : ℕ} {T : Type*} [AddCommGroup T] [Module (ZMod 3) T]
  {Γ : Type*} [Group Γ]

theorem markingCoordinates_all_frames {K A L E : Type*} [Field K] [Infinite K]
    [CommRing A] [Field L] [Field E] [Algebra K A] [Algebra K L] [MulAction Γ L]
    (ρ : Γ →* (T ≃ₗ[ZMod 3] T))
    (e : Marking g T → (A →ₐ[K] L)) (he : Function.Injective e)
    (action : ∀ σ m a, e (conjugate ρ σ m) a = σ • e m a)
    (m : Marking g T) (ι : L →+* E) :
    letI := geometricAction ρ g
    ∃ f : Coordinates (Marking g T) L, (∀ σ : Γ, σ • f = f) ∧
      ∀ (n : Marking g T) (a : Change g), (∀ i : Change g,
        ι (f.val (reframe (i * a) n)) = ι (f.val (reframe i n))) → a = 1 := by
  letI : MulAction Γ (Marking g T) := geometricAction ρ g
  obtain ⟨f, fixed, free, _⟩ := markingCoordinates ρ e he action m
  refine ⟨f, fixed, ?_⟩
  intro n a h
  obtain ⟨b, hb, _⟩ := levelThreeUniqueChange m n
  apply regularFrame53_rebased_free ι (fun i => f.val (reframe i m)) b free a
  intro i
  change ι (f.val (reframe (i * a * b) m)) = ι (f.val (reframe (i * b) m))
  change reframe b m = n at hb
  rw [change_mul (i * a) b m, change_mul i b m, hb]
  exact h i

end Q473Plus.Cad.LevelThree

