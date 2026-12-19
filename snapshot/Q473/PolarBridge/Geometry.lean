import Q473.Polar.Realization
import Q473.Polar.Blocks
import Q473.PolarBridge.IntegralMetric
import Q473.PolarBridge.Symplectic

namespace Q473.PolarBridge

open Q473.Polar Matrix
open scoped Matrix.Module

abbrev FourMatrix (R : Type*) := Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) R)

def levelOperator {R G : Type*} [Ring R] [AddCommGroup G]
    [Module (Matrix (Fin 2) (Fin 2) R) G] (B : FourMatrix R) (x : G × G) : G × G :=
  ((B • blockColumn x) 0, (B • blockColumn x) 1)

theorem levelOperator_numerator {R G : Type*} [Ring R] [StarRing R] [AddCommGroup G]
    [Module (Matrix (Fin 2) (Fin 2) R) G] (p : ℕ) (a c : ℤ) (z : R) (x : G × G) :
    levelOperator (polarNumerator (p : ℤ) a c (skewBlock z)) x =
      polarNum p a c (DistribSMul.toAddMonoidHom G (skewBlock z)) x := by
  unfold levelOperator
  rw [polarNumerator_smul]
  rfl

/-- The two geometric isomorphisms differ by an automorphism preserving
the target polarization. Its full automorphism group is finite. -/
structure FiniteOrbit {M : Type*} [AddCommGroup M] (f g : M ≃+ M) where
  Γ : Type
  [group : Group Γ]
  [finite : Finite Γ]
  [action : DistribMulAction Γ M]
  relation : ∃ γ : Γ, ∀ x, g x = γ • f x

variable {R Y ι : Type*} [Ring R] [StarRing R] [Fintype ι] [DecidableEq ι]

/-- External comparison data for one principally polarized variety.
Here G is two copies of the level group, and homology refers to the
fourth power. The marking of the product identifies its standard level
group with G × G, so a new marking is an automorphism of that group. -/
structure ModuliData (Y : Type*) (ρ : R →+* Matrix ι ι ℝ) where
  u : ℕ
  positive : 0 < u
  G : Type
  V : Type
  M : Type
  [groupG : AddCommGroup G]
  [groupV : AddCommGroup V]
  [groupM : AddCommGroup M]
  expG : ∀ x : G, (3 : ℕ) ^ u • x = 0
  expV : ∀ x : V, (3 : ℕ) ^ u • x = 0
  n : ℕ
  basis : M ≃+ (Fin n → ℤ)
  red : M →+ (G × G)
  ker : ∀ y, red y = 0 → ∃ z, y = (3 : ℕ) ^ u • z
  [matrixModule : Module (Matrix (Fin 2) (Fin 2) R) G]
  pair : FourMatrix R → G × G → G × G → V
  scale : ∀ (a : ℤ) H x y, pair (a • H) x y = a • pair H x y
  bil : ∀ (a : ℕ) x y, pair 1 (a • x) (a • y) = a ^ 2 • pair 1 x y
  pull : ∀ B x y, pair (star B * B) x y = pair 1 (levelOperator B x) (levelOperator B y)
  points : FourMatrix R → ((G × G) ≃+ (G × G)) → Y
  Iso : FourMatrix R → FourMatrix R → Type
  hom : ∀ H K, Iso H K → (M ≃+ M)
  faithful : ∀ H K, Function.Injective (hom H K)
  torsion : ∀ H K, Iso H K → G × G → G × G
  comparison : ∀ H K f x, red (hom H K f x) = torsion H K f (red x)
  classify : ∀ H K (α β : (G × G) ≃+ (G × G)),
    (blockRealization (blockRealization ρ) H).PosDef →
    (blockRealization (blockRealization ρ) H).det = 1 →
    (blockRealization (blockRealization ρ) K).PosDef →
    (blockRealization (blockRealization ρ) K).det = 1 →
    (∀ x y, pair H (α x) (α y) = pair 1 x y) →
    (∀ x y, pair K (β x) (β y) = pair 1 x y) →
    points H α = points K β → ∃ f : Iso H K, ∀ x, torsion H K f (α x) = β x
  Gal : Type
  σ : Gal → (G ≃+ G)
  rational : ∀ τ (B : Matrix (Fin 2) (Fin 2) R) x, σ τ (B • x) = B • σ τ x
  conjugate : ∀ H K, Gal → Iso H K → Iso H K
  conjugation : ∀ H K τ f x, red (hom H K (conjugate H K τ f) x) =
    blockAction (σ τ) (torsion H K f ((blockAction (σ τ)).symm (red x)))
  automorphisms : ∀ H K (f g : Iso H K), Nonempty (FiniteOrbit (hom H K f) (hom H K g))
  descent : ∀ H K f, (∀ τ, conjugate H K τ f = f) →
    ∃ F G : FourMatrix R, F * G = 1 ∧ G * F = 1 ∧ star F * K * F = H

theorem moduli_points {ρ : R →+* Matrix ι ι ℝ} (hρ : ∀ x, ρ (star x) = (ρ x)ᵀ)
    (D : ModuliData Y ρ) (z : R) (P : ℕ) :
    ∃ (H : PolarPrime P → FourMatrix R) (point : PolarPrime P → Y),
      (∀ s : PolarPrime P, star (polarNumerator (s.p : ℤ) s.a s.c (skewBlock z)) *
          polarNumerator (s.p : ℤ) s.a s.c (skewBlock z) = ((s.p : ℤ) ^ 2) • H s) ∧
      ∀ s t, point s = point t →
        ∃ F G : FourMatrix R, F * G = 1 ∧ G * F = 1 ∧ star F * H t * F = H s := by
  letI := D.groupG
  letI := D.groupV
  letI := D.groupM
  letI := D.matrixModule
  let Z := DistribSMul.toAddMonoidHom D.G (skewBlock z)
  choose H hGram hpos hdet using fun s : PolarPrime P =>
    fourthPower_realization ρ hρ (p := (s.p : ℤ)) (by exact_mod_cast s.prime.ne_zero)
      s.a s.c z s.root s.cross
  let mark := fun s : PolarPrime P => (levelChange s Z D.expG).symm
  have symplectic (s : PolarPrime P) (x y : D.G × D.G) :
      D.pair (H s) (mark s x) (mark s y) = D.pair 1 x y := by
    refine level_symplectic s z Z D.expG D.expV D.pair D.scale D.bil ?_ (H s) (hGram s) x y
    intro v w
    rw [D.pull, levelOperator_numerator, levelOperator_numerator]
  refine ⟨H, fun s => D.points (H s) (mark s), hGram, ?_⟩
  intro s t h
  obtain ⟨f,hf⟩ := D.classify (H s) (H t) (mark s) (mark t)
    (hpos s) (hdet s) (hpos t) (hdet t) (symplectic s) (symplectic t) h
  apply D.descent (H s) (H t) f
  intro τ
  obtain ⟨orb⟩ := D.automorphisms (H s) (H t) f (D.conjugate (H s) (H t) τ f)
  letI := orb.group
  letI := orb.finite
  letI := orb.action
  exact marked_iso_fixed_of_finite_automorphisms s t Z D.expG
    (AddEquiv.refl _) (D.hom (H s) (H t)) f (D.conjugate (H s) (H t) τ f)
    D.positive (D.faithful _ _) (D.σ τ) (D.rational τ (skewBlock z))
    (D.torsion (H s) (H t) f) hf D.red D.red D.ker orb.Γ D.basis orb.relation
    (D.comparison _ _ f) (D.conjugation _ _ τ f)

end Q473.PolarBridge
