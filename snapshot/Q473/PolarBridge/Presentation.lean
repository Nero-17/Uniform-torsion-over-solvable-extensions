import Q473.PolarBridge.Coleman
import Q473.PolarBridge.LevelField
import Q473.CountBridge.PolarLink

namespace Q473.PolarBridge
open Q473.Polar Matrix Q473.CountBridge AlgebraicGeometry CategoryTheory

/-- Homology and standard comparison inputs for the principally polarized
ambient product of a given member. No finiteness of the family is assumed. -/
structure PolarizedProduct (R : Type) [Ring R] (Y : Type*) (N u : ℕ) where
  S : Type
  A : Type
  [ringS : Ring S]
  [normA : NormedRing A]
  [starS : StarRing S]
  [starA : StarRing A]
  [finiteS : Module.Finite ℤ S]
  [alg : Algebra ℚ A]
  [fd : FiniteDimensional ℚ A]
  [nt : Nontrivial A]
  f : S →+* A
  hinj : Function.Injective f
  hstar : ∀ x, f (star x) = star (f x)
  hspan : Submodule.span ℚ (Set.range f) = ⊤
  rat : A →ₗ[ℚ] Matrix (Fin N) (Fin N) ℚ
  faithful : Function.Injective rat
  ρ : A →+* Matrix (Fin N) (Fin N) ℝ
  hρ : ∀ v, ρ (star v) = (ρ v)ᵀ
  norm : ∀ v, trace ((ρ v)ᵀ * ρ v) = ‖v‖ ^ 2
  pair : A →ₗ[ℚ] A →ₗ[ℚ] ℚ
  integral : ∀ x y, ∃ z : ℤ, pair (f x) (f y) = (z : ℚ)
  realizes : ∀ x y, (pair x y : ℝ) = trace ((ρ x)ᵀ * ρ y)
  moduli : ModuliData Y (ρ.comp f)
  same_level : moduli.u = u
  split : ZarhinFactor R S
  jz : ∃ t : Set S, t.Finite ∧ ∀ a : S, a * a = a →
    ∃ b ∈ t, b * b = b ∧ Nonempty (RightIdealIso a b)

noncomputable abbrev levelBound (N u : ℕ) : ℕ :=
  Nat.card (Matrix.GeneralLinearGroup (Fin N) (ZMod (3 ^ u)))

variable {k : Type} [Field k] [CharZero k] [Algebra ℚ k] [FiniteDimensional ℚ k]
    {Y : Scheme.{0}} {ι : Type*} {N u d : ℕ}
    {admissible : Problem k → Prop} {target : ∀ T Z : Scheme.{0}, (Z ⟶ T) → Prop}

/-- Data over one base field. The generators are the coordinates of the
level torsion. Their transforms are determined by the torsion action. -/
structure Presentation (y : Y ⟶ ptSpec k) (N u : ℕ)
    (K R : Type) [Field K] [Algebra ℚ K] [Ring R] where
  L : Type
  [field : Field L]
  [algQ : Algebra ℚ L]
  [algK : Algebra K L]
  [algk : Algebra k L]
  [towerK : IsScalarTower ℚ K L]
  [towerk : IsScalarTower ℚ k L]
  [finite : FiniteDimensional K L]
  [galois : IsGalois K L]
  generators : Set L
  generate : Algebra.adjoin K generators = ⊤
  action : (L ≃ₐ[K] L) → Matrix.GeneralLinearGroup (Fin N) (ZMod (3 ^ u))
  coordinates : ∀ σ τ, action σ = action τ → ∀ x ∈ generators, σ x = τ x
  product : PolarizedProduct R (FieldPoints y L) N u

theorem finite_representatives_of_geometry (y : Y ⟶ ptSpec k)
    (models : HasEligibleWeilModels y (d * levelBound N u) admissible)
    (geometry : HasStratifications admissible target) (lang : LangFor target)
    (K R : ι → Type) [∀ i, Field (K i)] [∀ i, Algebra ℚ (K i)]
    [∀ i, FiniteDimensional ℚ (K i)] [∀ i, Ring (R i)]
    (hbase : ∀ i, Module.finrank ℚ (K i) ≤ d)
    (D : ∀ i, Presentation y N u (K i) (R i)) :
    ∃ s : Set ι, s.Finite ∧ ∀ i, ∃ j ∈ s, Nonempty (R i ≃+* R j) := by
  let L := fun i => (D i).L
  letI : ∀ i, Field (L i) := fun i => (D i).field
  letI : ∀ i, Algebra ℚ (L i) := fun i => (D i).algQ
  letI : ∀ i, Algebra (K i) (L i) := fun i => (D i).algK
  letI : ∀ i, Algebra k (L i) := fun i => (D i).algk
  letI : ∀ i, IsScalarTower ℚ (K i) (L i) := fun i => (D i).towerK
  letI : ∀ i, IsScalarTower ℚ k (L i) := fun i => (D i).towerk
  letI : ∀ i, FiniteDimensional (K i) (L i) := fun i => (D i).finite
  letI : ∀ i, IsGalois (K i) (L i) := fun i => (D i).galois
  letI : ∀ i, FiniteDimensional ℚ (L i) := fun i => Module.Finite.trans (K i) (L i)
  have hext (i : ι) : Module.finrank (K i) (L i) ≤ levelBound N u :=
    level_field_degree_le (D i).generators (D i).generate (D i).action (D i).coordinates
  have points := polarPoints_of_geometry y L d (levelBound N u) models geometry lang
  let B := fun i => (D i).product
  let S := fun i => (B i).S
  let A := fun i => (B i).A
  letI : ∀ i, Ring (S i) := fun i => (B i).ringS
  letI : ∀ i, NormedRing (A i) := fun i => (B i).normA
  letI : ∀ i, StarRing (S i) := fun i => (B i).starS
  letI : ∀ i, StarRing (A i) := fun i => (B i).starA
  letI : ∀ i, Module.Finite ℤ (S i) := fun i => (B i).finiteS
  letI : ∀ i, Algebra ℚ (A i) := fun i => (B i).alg
  letI : ∀ i, FiniteDimensional ℚ (A i) := fun i => (B i).fd
  letI : ∀ i, Nontrivial (A i) := fun i => (B i).nt
  exact finite_endomorphism_rings R S A (fun i => FieldPoints y (L i))
    K L d (levelBound N u) hbase hext points
    (fun i => (B i).f) (fun i => (B i).hinj) (fun i => (B i).hstar)
    (fun i => (B i).hspan) N (fun i => (B i).rat) (fun i => (B i).faithful)
    (fun i => (B i).ρ) (fun i => (B i).hρ) (fun i => (B i).norm)
    (fun i => (B i).pair) (fun i => (B i).integral) (fun i => (B i).realizes)
    (fun i => (B i).moduli) (fun i => (B i).split) (fun i => (B i).jz)

end Q473.PolarBridge
