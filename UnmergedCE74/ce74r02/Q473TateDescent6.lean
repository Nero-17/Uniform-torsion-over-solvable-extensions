import Q473TateFrameCoordinates
import Q473TateFiber6

namespace Q473Plus.Cad.TateFrame

open Q473Plus.Cad.Fiber6

theorem fixedCoordinatesDescent6
    {K A L M Γ G : Type*} [Field K] [Infinite K] [CommRing A] [Field L]
    [Algebra K A] [Algebra K L] [Finite M] [Group Γ] [Group G]
    [MulAction G M] [MulAction Γ M] [MulAction Γ L]
    (e : M → (A →ₐ[K] L)) (he : Function.Injective e)
    (action : ∀ (σ : Γ) (m : M) (a : A), e (σ • m) a = σ • e m a)
    (commute : ∀ (σ : Γ) (g : G) (m : M), σ • (g • m) = g • (σ • m))
    (free : ∀ (m : M) (g : G), g • m = m → g = 1)
    (trans : ∀ m n : M, ∃ g : G, g • m = n)
    (m : M) :
    ∃ f : Coordinates M L, (∀ σ : Γ, σ • f = f) ∧
      (∀ g : G, (∀ i : G, f.val ((i * g) • m) = f.val (i • m)) → g = 1) ∧
      (∃! s : ∀ n : M, {w : G → L // Fiber6.orbit n w =
          Fiber6.orbit m (fun i : G => f.val (i • m))},
        (∀ (σ : Γ) (n : M) (i : G), (s (σ • n)).val i = σ • (s n).val i) ∧
        (∀ (g : G) (n : M) (i : G), (s (g • n)).val i = (s n).val (i * g))) := by
  obtain ⟨f, fixed, regular, _⟩ := fixedCoordinates e he action commute free trans m
  refine ⟨f, fixed, regular, ?_⟩
  have equiv (σ : Γ) (x : M) : f.val (σ • x) = σ • f.val x := by
    have h := congrArg (fun z : Coordinates M L => z.val (σ • x)) (fixed σ).symm
    change f.val (σ • x) = σ • f.val (σ⁻¹ • σ • x) at h
    rw [inv_smul_smul] at h
    exact h
  refine Fiber6.reconstruct (Γ := Γ) free trans (fun n i => f.val (i • n)) ?_ ?_ m
  · intro g n i
    exact congrArg f.val (mul_smul i g n).symm
  · intro σ n i
    change f.val (i • σ • n) = σ • f.val (i • n)
    rw [← commute, equiv]

end Q473Plus.Cad.TateFrame

