import FiniteFrame53

namespace Q473Plus.Cad

def frameOrbit53 (G M L : Type*) [Group G] [MulAction G M] :=
  Quot (fun x y : M × (G → L) =>
    ∃ g : G, x.1 = g • y.1 ∧ ∀ i : G, x.2 i = y.2 (i * g))

variable {G M L Γ : Type*} [Group G] [MulAction G M]

def frameOrbitMap53 (n : M) (w : G → L) : frameOrbit53 G M L :=
  Quot.mk _ (n, w)

theorem frameOrbitDiag53 (g : G) (n : M) (w : G → L) :
    frameOrbitMap53 (g • n) (fun i => w (i * g)) = frameOrbitMap53 n w :=
  Quot.sound ⟨g, rfl, fun _ => rfl⟩

variable [Group Γ] [MulAction Γ M] [MulAction Γ L]

private def frameOrbitMove53
    (commute : ∀ (σ : Γ) (g : G) (m : M), σ • (g • m) = g • (σ • m))
    (σ : Γ) : frameOrbit53 G M L → frameOrbit53 G M L :=
  Quot.lift (fun x : M × (G → L) =>
    frameOrbitMap53 (σ • x.1) (fun i : G => σ • x.2 i)) (by
      intro x y h
      obtain ⟨g, hm, hw⟩ := h
      apply Quot.sound
      exact ⟨g, (congrArg (fun m : M => σ • m) hm).trans (commute σ g y.1),
        fun i => congrArg (fun a : L => σ • a) (hw i)⟩)

def frameOrbitAction53
    (commute : ∀ (σ : Γ) (g : G) (m : M), σ • (g • m) = g • (σ • m)) :
    MulAction Γ (frameOrbit53 G M L) where
  smul := frameOrbitMove53 commute
  one_smul := by
    intro z
    refine Quot.inductionOn z ?_
    intro x
    change frameOrbitMap53 ((1 : Γ) • x.1) (fun i : G => (1 : Γ) • x.2 i) =
      frameOrbitMap53 x.1 x.2
    simp only [one_smul]
  mul_smul := by
    intro σ τ z
    refine Quot.inductionOn z ?_
    intro x
    change frameOrbitMap53 ((σ * τ) • x.1) (fun i : G => (σ * τ) • x.2 i) =
      frameOrbitMap53 (σ • τ • x.1) (fun i : G => σ • τ • x.2 i)
    simp only [mul_smul]

theorem frameOrbitField53
    (commute : ∀ (σ : Γ) (g : G) (m : M), σ • (g • m) = g • (σ • m))
    (σ : Γ) (n : M) (w : G → L) :
    letI := frameOrbitAction53 (L := L) commute
    frameOrbitMap53 (σ • n) (fun i => σ • w i) = σ • frameOrbitMap53 n w := by
  rfl

end Q473Plus.Cad
