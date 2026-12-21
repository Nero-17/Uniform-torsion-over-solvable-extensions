import FiniteFrame53

namespace Q473Plus.Cad.TateFrame

structure Coordinates (M L : Type*) where
  val : M → L

variable {K A L M Γ G : Type*} [Field K] [Infinite K] [CommRing A] [Field L]
  [Algebra K A] [Algebra K L] [Finite M] [Group Γ] [Group G]
  [MulAction G M] [MulAction Γ M] [MulAction Γ L]

instance : MulAction Γ (Coordinates M L) where
  smul σ f := ⟨fun x => σ • f.val (σ⁻¹ • x)⟩
  one_smul f := by
    change Coordinates.mk (fun x => (1 : Γ) • f.val ((1 : Γ)⁻¹ • x)) = f
    simp only [inv_one, one_smul]
  mul_smul σ τ f := by
    change Coordinates.mk (fun x => (σ * τ) • f.val ((σ * τ)⁻¹ • x)) =
      Coordinates.mk (fun x => σ • τ • f.val (τ⁻¹ • σ⁻¹ • x))
    simp only [mul_inv_rev, mul_smul]

theorem fixedCoordinates
    (e : M → (A →ₐ[K] L)) (he : Function.Injective e)
    (action : ∀ (σ : Γ) (m : M) (a : A), e (σ • m) a = σ • e m a)
    (commute : ∀ (σ : Γ) (g : G) (m : M), σ • (g • m) = g • (σ • m))
    (free : ∀ (m : M) (g : G), g • m = m → g = 1)
    (trans : ∀ m n : M, ∃ g : G, g • m = n)
    (m : M) :
    ∃ f : Coordinates M L, (∀ σ : Γ, σ • f = f) ∧
      (∀ g : G, (∀ i : G, f.val ((i * g) • m) = f.val (i • m)) → g = 1) ∧
      (∃! c : Γ → G, (∀ σ, c σ • m = σ • m) ∧
        (∀ (σ : Γ) (i : G), f.val ((i * c σ) • m) = σ • f.val (i • m)) ∧
        c 1 = 1 ∧ (∀ σ τ, c (σ * τ) = c τ * c σ)) := by
  classical
  let move (n x : M) : G := Classical.choose (trans n x)
  have hm (n x : M) : move n x • n = x := Classical.choose_spec (trans n x)
  have uniq (n x : M) (g : G) (h : g • n = x) : move n x = g := by
    apply inv_mul_eq_one.mp
    apply free n
    rw [mul_smul, h]
    exact (congrArg (fun z => (move n x)⁻¹ • z) (hm n x).symm).trans (inv_smul_smul (move n x) n)
  let q : M → (G → L) → Coordinates M L := fun n w => ⟨fun x => w (move n x)⟩
  have diag (g : G) (n : M) (w : G → L) :
      q (g • n) (fun i => w (i * g)) = q n w := by
    change Coordinates.mk (fun x => w (move (g • n) x * g)) = Coordinates.mk (fun x => w (move n x))
    congr 1
    funext x
    exact congrArg w (uniq n x (move (g • n) x * g) (by rw [mul_smul, hm])).symm
  have compat (σ : Γ) (n : M) (w : G → L) :
      q (σ • n) (fun i => σ • w i) = σ • q n w := by
    change Coordinates.mk (fun x => σ • w (move (σ • n) x)) =
      Coordinates.mk (fun x => σ • w (move n (σ⁻¹ • x)))
    congr 1
    funext x
    rw [uniq (σ • n) x (move n (σ⁻¹ • x)) (by rw [← commute, hm, smul_inv_smul])]
  obtain ⟨y,v,point,regular,_,_,cocycle⟩ :=
    finiteFrame53 (Γ := Γ) (G := G) (Y := Coordinates M L) e he action commute free trans q diag compat m
  have coord (i : G) : y.val.val (i • m) = v m i := by
    rw [← point m]
    exact congrArg (v m) (uniq m (i • m) i rfl)
  refine ⟨y.val, y.property, ?_, ?_⟩
  · simpa only [coord] using regular m
  · simpa only [coord] using cocycle

end Q473Plus.Cad.TateFrame



