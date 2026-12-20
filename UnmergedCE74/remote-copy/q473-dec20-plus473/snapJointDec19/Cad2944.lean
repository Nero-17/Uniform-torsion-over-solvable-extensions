import Mathlib

namespace Q473Plus.Cad

variable {G Γ I K L : Type} [Group G] [Group Γ] [MulAction G I]
  [Group K] [Group L]

/-- The image on the chosen stalk of the subgroup fixing its embedding. -/
private def cad2944ResidueStalkImage (c : G → I → Γ) (ρ : K →* G) (i : I) : Set Γ :=
  {z | ∃ σ : K, ρ σ • i = i ∧ c (ρ σ) i = z}

private theorem cad2944ResidueStalk_transport (c : G → I → Γ)
    (mul : ∀ g h i, c (g * h) i = c g (h • i) * c h i)
    (ρ : K →* G) (τ : L →* G) (i : I) (g : G)
    (transport : ∀ a, ∃ b, τ b * g = g * ρ a)
    (reverse : ∀ b, ∃ a, τ b * g = g * ρ a) :
    cad2944ResidueStalkImage c τ (g • i) =
      (fun z => c g i * z * (c g i)⁻¹) '' cad2944ResidueStalkImage c ρ i := by
  have fix (a : K) (b : L) (e : τ b * g = g * ρ a) :
      τ b • (g • i) = g • i ↔ ρ a • i = i := by
    rw [← mul_smul, e, mul_smul]
    exact (MulAction.injective g).eq_iff
  have val (a : K) (b : L) (e : τ b * g = g * ρ a) (ha : ρ a • i = i) :
      c g i * c (ρ a) i * (c g i)⁻¹ = c (τ b) (g • i) := by
    have h := congrArg (fun t => c t i) e
    change c (τ b * g) i = c (g * ρ a) i at h
    rw [mul, mul, ha] at h
    rw [← h, mul_inv_cancel_right]
  ext z
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, e⟩ := reverse b
    have ha := (fix a b e).mp hb
    exact ⟨_, ⟨a, ha, rfl⟩, val a b e ha⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    obtain ⟨b, e⟩ := transport a
    exact ⟨b, (fix a b e).mpr ha, (val a b e ha).symm⟩

private theorem cad2944ResidueStalk_conjugacy (c : G → I → Γ)
    (mul : ∀ g h i, c (g * h) i = c g (h • i) * c h i)
    (ρ : K →* G) (τ : L →* G) (i j : I) (g : G)
    (conj : ∀ x, x ∈ τ.range ↔ ∃ y ∈ ρ.range, x = g * y * g⁻¹)
    (trans : ∀ u v : I, ∃ b : L, τ b • u = v) :
    ∃ γ : Γ, cad2944ResidueStalkImage c τ j =
      (fun z => γ * z * γ⁻¹) '' cad2944ResidueStalkImage c ρ i := by
  obtain ⟨t, ht⟩ := trans (g • i) j
  have hj : (τ t * g) • i = j := by rw [mul_smul, ht]
  refine ⟨c (τ t * g) i, ?_⟩
  rw [← hj]
  apply cad2944ResidueStalk_transport c mul ρ τ i (τ t * g)
  · intro a
    obtain ⟨b, hb⟩ := (conj _).mpr ⟨ρ a, ⟨a, rfl⟩, rfl⟩
    refine ⟨t * b * t⁻¹, ?_⟩
    rw [map_mul, map_mul, map_inv, hb]
    group
  · intro b
    obtain ⟨_, ⟨a, rfl⟩, he⟩ :=
      (conj (τ (t⁻¹ * b * t))).mp ⟨_, rfl⟩
    rw [map_mul, map_mul, map_inv] at he
    refine ⟨a, ?_⟩
    calc
      _ = τ t * (τ t⁻¹ * τ b * τ t) * g := by rw [map_inv]; group
      _ = _ := by rw [map_inv, he]; group

end Q473Plus.Cad

namespace Q473Plus.Cad

variable {G Γ I K L : Type} [Group G] [Group Γ] [MulAction G I]
  [Group K] [Group L] [MulAction K I] [MulAction L I]
  (c : G → I → Γ)
  (mul : ∀ g h i, c (g * h) i = c g (h • i) * c h i)
  (ρ : K →* G) (act : ∀ (a : K) (u : I), ρ a • u = a • u)
  (i : I)

include mul act in
private def cad2944OrbitStalkHom : MulAction.stabilizer K i →* Γ where
  toFun a := c (ρ a) i
  map_one' := by
    change c (ρ 1) i = 1
    rw [map_one]
    have e := mul 1 1 i
    rw [one_mul, one_smul] at e
    exact mul_left_cancel (e.symm.trans (mul_one _).symm)
  map_mul' a b := by
    change c (ρ ((a : K) * (b : K))) i = c (ρ a) i * c (ρ b) i
    have h : (b : K) • i = i := b.property
    rw [map_mul, mul, act, h]

end Q473Plus.Cad

namespace Q473Plus.Cad

/-- A finite list of configuration representatives works for the actual
stabilizer representations, with independently chosen marked stalks. -/
private theorem cad2944_stabilizer_representatives
    {G Γ I X : Type} [Group G] [Group Γ] [MulAction G I]
    {K : X → Type} [∀ x, Group (K x)] [∀ x, MulAction (K x) I]
    (c : G → I → Γ)
    (mul : ∀ g h i, c (g * h) i = c g (h • i) * c h i)
    (ρ : ∀ x, K x →* G) (i : X → I)
    (act : ∀ x (a : K x) (u : I), ρ x a • u = a • u)
    (trans : ∀ x (u v : I), ∃ b : K x, b • u = v)
    (σ : ∀ x, MulAction.stabilizer (K x) (i x) →* Γ)
    (block : ∀ x (a : MulAction.stabilizer (K x) (i x)),
      σ x a = c (ρ x a) (i x))
    (finite : ∃ s : Set X, s.Finite ∧ ∀ x, ∃ y ∈ s, ∃ g : G,
      (fun z => g * z * g⁻¹) '' Set.range (ρ x) = Set.range (ρ y)) :
    ∃ s : Set X, s.Finite ∧ ∀ x, ∃ y ∈ s, ∃ γ : Γ,
      (fun z => γ * z * γ⁻¹) '' Set.range (σ x) = Set.range (σ y) := by
  have stalk (x : X) : Set.range (σ x) = cad2944ResidueStalkImage c (ρ x) (i x) := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, (act x a (i x)).trans a.property, (block x a).symm⟩
    · rintro ⟨a, ha, rfl⟩
      let b : MulAction.stabilizer (K x) (i x) := ⟨a, (act x a (i x)).symm.trans ha⟩
      exact ⟨b, block x b⟩
  obtain ⟨s, hs, cover⟩ := finite
  refine ⟨s, hs, ?_⟩
  intro x
  obtain ⟨y, hy, g, hg⟩ := cover x
  have conj : ∀ z, z ∈ (ρ y).range ↔ ∃ w ∈ (ρ x).range, z = g * w * g⁻¹ := by
    intro z
    change z ∈ Set.range (ρ y) ↔ ∃ w ∈ Set.range (ρ x), z = g * w * g⁻¹
    rw [← hg]
    constructor
    · rintro ⟨w, hw, he⟩
      exact ⟨w, hw, he.symm⟩
    · rintro ⟨w, hw, he⟩
      exact ⟨w, hw, he.symm⟩
  have move : ∀ u v : I, ∃ b : K y, ρ y b • u = v := by
    intro u v
    obtain ⟨b, hb⟩ := trans y u v
    exact ⟨b, (act y b u).trans hb⟩
  obtain ⟨γ, hγ⟩ := cad2944ResidueStalk_conjugacy c mul (ρ x) (ρ y) (i x) (i y) g conj move
  exact ⟨y, hy, γ, by rw [stalk x, stalk y, hγ]⟩

end Q473Plus.Cad

namespace Q473Plus.Cad

/-- The cocycle itself supplies the representation on each marked stalk. -/
private theorem cad2944_orbit_representatives
    {G Γ I X : Type} [Group G] [Group Γ] [MulAction G I]
    {K : X → Type} [∀ x, Group (K x)] [∀ x, MulAction (K x) I]
    (c : G → I → Γ)
    (mul : ∀ g h i, c (g * h) i = c g (h • i) * c h i)
    (ρ : ∀ x, K x →* G) (i : X → I)
    (act : ∀ x (a : K x) (u : I), ρ x a • u = a • u)
    (trans : ∀ x (u v : I), ∃ b : K x, b • u = v)
    (finite : ∃ s : Set X, s.Finite ∧ ∀ x, ∃ y ∈ s, ∃ g : G,
      (fun z => g * z * g⁻¹) '' Set.range (ρ x) = Set.range (ρ y)) :
    ∃ s : Set X, s.Finite ∧ ∀ x, ∃ y ∈ s, ∃ γ : Γ,
      (fun z => γ * z * γ⁻¹) '' Set.range (cad2944OrbitStalkHom c mul (ρ x) (act x) (i x)) =
        Set.range (cad2944OrbitStalkHom c mul (ρ y) (act y) (i y)) := by
  exact cad2944_stabilizer_representatives c mul ρ i act trans
    (fun x => cad2944OrbitStalkHom c mul (ρ x) (act x) (i x)) (fun _ _ => rfl) finite

end Q473Plus.Cad

namespace Q473Plus.Cad

/-- Configuration finiteness on each affine chart gives one finite list
of residue images, allowing arbitrary choices of marked blocks. -/
theorem cad2944_finite_affine_cover
    {G Γ I X A : Type} [Group G] [Group Γ] [MulAction G I]
    {K : X → Type} [∀ x, Group (K x)] [∀ x, MulAction (K x) I]
    (c : G → I → Γ)
    (mul : ∀ g h i, c (g * h) i = c g (h • i) * c h i)
    (ρ : ∀ x, K x →* G) (i : X → I)
    (act : ∀ x (a : K x) (u : I), ρ x a • u = a • u)
    (trans : ∀ x (u v : I), ∃ b : K x, b • u = v)
    (charts : Set A) (hf : charts.Finite) (U : A → Set X)
    (cover : ∀ x, ∃ a ∈ charts, x ∈ U a)
    (localFin : ∀ a ∈ charts, ∃ s : Set X, s.Finite ∧
      ∀ x ∈ U a, ∃ y ∈ s, ∃ g : G,
        (fun z => g * z * g⁻¹) '' Set.range (ρ x) = Set.range (ρ y)) :
    ∃ s : Set X, s.Finite ∧ ∀ x, ∃ y ∈ s, ∃ γ : Γ,
      (fun z => γ * z * γ⁻¹) '' Set.range (cad2944OrbitStalkHom c mul (ρ x) (act x) (i x)) =
        Set.range (cad2944OrbitStalkHom c mul (ρ y) (act y) (i y)) := by
  apply cad2944_orbit_representatives c mul ρ i act trans
  choose s hs rep using fun a : ↥charts => localFin a.val a.property
  letI : Finite ↥charts := hf.to_subtype
  refine ⟨⋃ a, s a, Set.finite_iUnion hs, ?_⟩
  intro x
  obtain ⟨a, ha, hx⟩ := cover x
  obtain ⟨y, hy, g, hg⟩ := rep ⟨a, ha⟩ x hx
  exact ⟨y, Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hy⟩, g, hg⟩

end Q473Plus.Cad

