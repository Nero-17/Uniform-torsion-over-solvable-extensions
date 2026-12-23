import Mathlib

namespace Q473.Pair2316A

variable {R V G ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [Group G] [DistribMulAction G V] [SMulCommClass G R V]

-- Coordinates in the given integral basis identify the extended lattice with T^ι.
def intersection (T : Submodule R V) (line : Set (ι → V)) : Set (ι → T) :=
  {x | (fun i => (x i : V)) ∈ line}

def congr (T : Submodule R V) (ℓ : R) (n : ℕ) (x y : T) : Prop :=
  ∃ z : T, (x : V) - (y : V) = ℓ ^ n • (z : V)

def reduce (T : Submodule R V) (ℓ : R) (n : ℕ) (x : ι → T) :
    ι → Quot (congr T ℓ n) := fun i => Quot.mk _ (x i)

variable (T : Submodule R V) (integral : ∀ g : G, ∀ x ∈ T, g • x ∈ T)

def onT (g : G) (x : T) : T := ⟨g • (x : V), integral g x x.property⟩

def induced (ℓ : R) (n : ℕ) (g : G) (x : ι → Quot (congr T ℓ n)) :
    ι → Quot (congr T ℓ n) := fun i =>
  Quot.map (onT T integral g) (by
    intro u v h
    obtain ⟨z,hz⟩ := h
    refine ⟨onT T integral g z, ?_⟩
    change g • (u : V) - g • (v : V) = ℓ ^ n • (g • (z : V))
    rw [← smul_sub, hz, smul_comm g (ℓ ^ n)]) (x i)

theorem stable (line : Set (ι → V))
    (preserves : ∀ g : G, ∀ x ∈ line, (fun i => g • x i) ∈ line)
    (ℓ : R) (n : ℕ) :
    (∀ g : G, ∀ x ∈ intersection T line,
      (fun i => onT T integral g (x i)) ∈ intersection T line ∧
      (fun i => onT T integral g⁻¹ (x i)) ∈ intersection T line) ∧
    (∀ g : G, ∀ y ∈ reduce T ℓ n '' intersection T line,
      induced T integral ℓ n g y ∈ reduce T ℓ n '' intersection T line ∧
      induced T integral ℓ n g⁻¹ y ∈ reduce T ℓ n '' intersection T line) := by
  have liftMem (g : G) (x : ι → T) (hx : x ∈ intersection T line) :
      (fun i => onT T integral g (x i)) ∈ intersection T line :=
    preserves g (fun i => (x i : V)) hx
  refine ⟨fun g x hx => ⟨liftMem g x hx, liftMem g⁻¹ x hx⟩, ?_⟩
  rintro g _ ⟨x,hx,rfl⟩
  exact ⟨⟨_, liftMem g x hx, rfl⟩, ⟨_, liftMem g⁻¹ x hx, rfl⟩⟩

end Q473.Pair2316A
