import Q473Plus.Cad.StableAffineOpen

open PrimeSpectrum
namespace Q473Plus.Cad
variable {G R : Type*} [Group G] [CommRing R]

def regularOpen (c : G → R) : Set (PrimeSpectrum R) :=
  {p | ∀ g : G, g ≠ 1 → ∃ x : G, c (x * g⁻¹) - c x ∉ p.asIdeal}

theorem regularOpen_isOpen [Finite G] (c : G → R) : IsOpen (regularOpen c) := by
  have eq : regularOpen c = ⋂ g : {g : G // g ≠ 1}, ⋃ x : G,
      (basicOpen (c (x * g.val⁻¹) - c x) : Set (PrimeSpectrum R)) := by
    ext p
    simp only [regularOpen,Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_iUnion,
      SetLike.mem_coe,mem_basicOpen]
    exact ⟨fun h g => h g.val g.property,fun h g hg => h ⟨g,hg⟩⟩
  rw [eq]
  exact isOpen_iInter_of_finite fun g => isOpen_iUnion fun x => (basicOpen _).isOpen

variable [Algebra ℚ R] (σ : G →* (R ≃ₐ[ℚ] R)) (c : G → R)
  (coord : ∀ u x : G, σ u (c x) = c (x * u⁻¹))
include coord

theorem regularOpen_stable (u : G) (p : PrimeSpectrum R) (hp : p ∈ regularOpen c) :
    comap (σ u).toAlgHom.toRingHom p ∈ regularOpen c := by
  intro g hg
  have hne : u * g * u⁻¹ ≠ 1 := by
    intro e
    apply hg
    calc
      g = u⁻¹ * (u * g * u⁻¹) * u := by group
      _ = 1 := by rw [e]; group
  obtain ⟨x,hx⟩ := hp _ hne
  refine ⟨x * u,?_⟩
  change σ u (c (x * u * g⁻¹) - c (x * u)) ∉ p.asIdeal
  rw [map_sub,coord,coord,mul_inv_cancel_right]
  rw [show x * u * g⁻¹ * u⁻¹ = x * (u * g * u⁻¹)⁻¹ by group]
  exact hx

theorem regularOpen_free {L : Type*} [Field L] (y : R →+* L)
    (p : PrimeSpectrum R) (ker : p.asIdeal = RingHom.ker y)
    (hp : p ∈ regularOpen c) (g : G) (fixed : ∀ r, y (σ g r) = y r) : g = 1 := by
  by_contra h
  obtain ⟨x,hx⟩ := hp g h
  apply hx
  rw [ker,RingHom.mem_ker,map_sub,← coord,fixed,sub_self]

theorem regularOpen_basic [Fintype G] (p : PrimeSpectrum R) (hp : p ∈ regularOpen c) :
    ∃ f : R, (∀ g : G, σ g f = f) ∧ p ∈ basicOpen f ∧
      (basicOpen f : Set _) ⊆ regularOpen c := by
  let : MulSemiringAction G R :=
    { smul := fun g r => σ g r
      one_smul := fun r => by change σ 1 r = r; rw [map_one]; rfl
      mul_smul := fun g h r => by change σ (g*h) r = σ g (σ h r); rw [map_mul]; rfl
      smul_zero := fun g => (σ g).map_zero
      smul_add := fun g => (σ g).map_add
      smul_one := fun g => (σ g).map_one
      smul_mul := fun g => (σ g).map_mul }
  exact stable_basic_open (G := G) _ (regularOpen_isOpen c)
    (regularOpen_stable σ c coord) p hp

theorem regularOpen_point [Fintype G] {L : Type*} [Field L] (y : R →+* L)
    (free : ∀ g : G, (∀ x, y (c (x * g⁻¹)) = y (c x)) → g = 1) :
    ∃ f : R, (∀ g : G, σ g f = f) ∧ y f ≠ 0 ∧
      (basicOpen f : Set _) ⊆ regularOpen c := by
  let p : PrimeSpectrum R := ⟨RingHom.ker y, RingHom.ker_isPrime y⟩
  have hp : p ∈ regularOpen c := by
    intro g hg
    by_contra! h
    apply hg
    apply free
    intro x
    have e : c (x * g⁻¹) - c x ∈ RingHom.ker y := h x
    rwa [RingHom.mem_ker,map_sub,sub_eq_zero] at e
  obtain ⟨f,inv,hf,sub⟩ := regularOpen_basic σ c coord p hp
  exact ⟨f,inv,(mem_basicOpen _ _).mp hf,sub⟩

end Q473Plus.Cad


