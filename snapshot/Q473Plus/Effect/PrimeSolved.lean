import Q473Plus.Effect.UniformLogMachine
import Q473Plus.Effect.PatchGeometry
import Q473Plus.Effect.UnitOutside
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain
noncomputable section
open scoped Classical
attribute [local instance] MinimalDescent.num
set_option synthInstance.maxSize 1600
variable {X : Scheme.{0}} {K I : Type} [Field K] [NumberField K]
  (π : X ⟶ Spec (CommRingCat.of K))

/-- Solved on the singleton patch, using the actual finite primes, the
empty excluded set and the embedding of the contact presentation. -/
def primeSolved {R : Type} [CommRing R] [Algebra K R] (j : Spec (CommRingCat.of R) ⟶ X)
    [IsOpenImmersion j] {m n u w : ℕ} (g : X ⟶ projective I) (e : Fin m ≃ I)
    (α : K) (x : Fin n → R)
    {z : Fin u → R} {z' : Fin w → R} (P : ChartSystem j z) (Q : ChartSystem j z')
    (N : ℤ) (out : Cut) : Prop :=
    ∃ a, [j ''ᵁ ⊤][out.1]? = some a ∧
      let Z := ((a : Set X) ∩ interior {y : X |
        IsUnit (MvPolynomial.eval₂Hom (rawBase π) (fun i => affineRawValue j (x i))
          (chartPoly α n out.2) y)})ᶜ
      IsClosed Z ∧ Z ≠ Set.univ ∧
      ∀ (y : Spec (CommRingCat.of (AlgebraicClosure K)) ⟶ X),
        y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) →
        y (IsLocalRing.closedPoint (AlgebraicClosure K)) ∉ Z →
        y (IsLocalRing.closedPoint (AlgebraicClosure K)) ∉ (⊤ : X.IdealSheafData).support →
        ∀ D : MinimalDescent π y, Module.finrank K D.F ≤ 1 →
        (∃! t, t ≫ 𝟙 X = y) ∧
        ∀ t, t ≫ 𝟙 X = y →
        P.heightAt t - Q.heightAt t ≤
          (∑ᶠ w : HeightOneSpectrum (𝓞 D.F),
            if homogeneousHit (Spec.preimage (D.desc.val ≫ π)).hom (w.valuation D.F) [1] True
                (fun v : Fin m → D.F => hasCoordinates (D.desc.val ≫ g) (v ∘ e.symm))
                (fun v => (∀ i, w.valuation D.F (v i) ≤ 1) ∧ ∃ i, w.valuation D.F (v i) = 1)
            then Real.log w.asIdeal.absNorm else 0) / Module.finrank ℚ D.F +
          Real.log |(NumberField.discr D.F : ℝ)| / Module.finrank ℚ D.F +
          ((1/2 : ℚ) : ℝ) * (P.heightAt t - Q.heightAt t) + N

set_option maxHeartbeats 1200000 in
theorem singleton_of_prime {R : Type} [CommRing R] [Algebra K R]
    (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
    (base : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    {m n u w : ℕ} (g : X ⟶ projective I) (e : Fin m ≃ I) (α : K) (x : Fin n → R)
    {z : Fin u → R} {z' : Fin w → R} (P : ChartSystem j z) (Q : ChartSystem j z')
    (N : ℤ) (out : Cut) (h : primeSolved π j g e α x P Q N out) :
    singletonSolved π j α x P Q N out m := by
  obtain ⟨a,index,closed,proper,valid⟩ := h
  have ha : a = j ''ᵁ ⊤ := by
    cases h : out.1 with
    | zero => exact (Option.some.inj (by simpa [h] using index : some (j ''ᵁ ⊤) = some a)).symm
    | succ i => simp [h] at index
  subst a
  refine ⟨_,index,?_⟩
  dsimp only
  rw [← exception_eq_chartEval π j α x base, exception_eq_unitOpen π j α x base]
  refine ⟨closed,proper,?_⟩
  intro y hy ho ha D deg
  obtain ⟨uniq,ineq⟩ := valid y hy ho ha D deg
  refine ⟨uniq,?_⟩
  intro t ht
  refine ⟨HeightOneSpectrum (𝓞 D.F),WithZero (Multiplicative ℤ),inferInstance,
    fun w => w.valuation D.F,fun w => w.asIdeal.absNorm,
    fun w v => (∀ i, w.valuation D.F (v i) ≤ 1) ∧ ∃ i, w.valuation D.F (v i) = 1,
    fun v => hasCoordinates (D.desc.val ≫ g) (v ∘ e.symm),fun _ => True,?_⟩
  have bound := ineq t ht
  have r : (Spec.preimage (D.desc.val ≫ π)).hom = algebraMap K D.F := by
    rw [D.desc.property, Spec.preimage_map]; rfl
  rw [r] at bound
  exact bound

/-- Restriction of Solvers.prescribed_correct to one affine patch,
the identity modification, [1] and no excluded primes. The algorithm is
chosen before all geometric and arithmetic data. -/
def primeSolverReference : Prop :=
  ∃ solver : Input × ℤ →. Cut, Partrec solver ∧
  ∀ (input : Input) {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    (π : X ⟶ Spec (CommRingCat.of K)) {I : Type} [Fintype I]
    (g : X ⟶ projective I) (D : X.Modules),
  IsProper π → Smooth π → IsIntegral X →
  IsClosedImmersion (prod.lift (𝟙 X ≫ π) g) →
  IsClosedImmersion (prod.lift π g) →
  (∀ x : X, ∃ (Y : Scheme.{0}) (p : Y ⟶ X), Etale p ∧
    ∃ y, p y = x ∧ crossing (idealStalk ((⊤ : X.IdealSheafData).comap p) y)) →
  isLineModule D → bigLine π D →
  ∀ {R : Type} [CommRing R] [Algebra K R] (j : Spec (CommRingCat.of R) ⟶ X)
      [IsOpenImmersion j], j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K R)) →
      IsIso ((𝟙 X) ∣_ (j ''ᵁ ⊤)) → ((j ''ᵁ ⊤) : Set X).Nonempty →
    ∀ {m n u w : ℕ} (e : Fin m ≃ I) (α : K) (x : Fin n → R)
      {z : Fin u → R} {z' : Fin w → R} (P : ChartSystem j z) (Q : ChartSystem j z'),
    IsAffineOpen (j ''ᵁ ⊤) →
    (∀ i, rawRegular (j ''ᵁ ⊤) (affineRawValue j (x i))) →
    (∀ s : ∀ a : X, X.presheaf.stalk a, rawRegular (j ''ᵁ ⊤) s →
      ∃ p : MvPolynomial (Fin n) K, ∀ a ∈ j ''ᵁ ⊤,
        MvPolynomial.eval₂Hom (rawBase π) (fun i => affineRawValue j (x i)) p a = s a) →
    (∀ (F : Type) [Field F] (y : Spec (CommRingCat.of F) ⟶ X)
      (hy : y (IsLocalRing.closedPoint F) ∈ j ''ᵁ ⊤),
      pointTuple j x y hy = List.ofFn fun i =>
        Scheme.stalkClosedPointTo y (affineRawValue j (x i) (y (IsLocalRing.closedPoint F)))) →
    (∀ k : K, ∀ y : X, rawBase π k y = π.stalkMap y
      ((Spec.preimage ((Spec (CommRingCat.of K)).fromSpecStalk (π y))).hom k)) →
    (∀ p ∈ [(1 : MvPolynomial (Fin m) K)], ∃ d, p.IsHomogeneous d) →
    (∀ (F : Type) [Field F] (a : Spec (CommRingCat.of F) ⟶ X) (v : Fin m → F),
      hasCoordinates (a ≫ g) (v ∘ e.symm) →
      (a (IsLocalRing.closedPoint F) ∈ (⊤ : X.IdealSheafData).support ↔
        ∀ p ∈ [(1 : MvPolynomial (Fin m) K)], p.eval₂ (Spec.preimage (a ≫ π)).hom v = 0)) →
    logInput π (fixedLog π ⊤) D g j e α x P Q input → 0 < topologicalKrullDim X →
    ∀ N : ℤ, ∃ out ∈ solver (input,N), primeSolved π j g e α x P Q N out

set_option maxHeartbeats 1400000 in
theorem uniformLogReference_of_prime (h : primeSolverReference) : uniformLogReference := by
  obtain ⟨solver,recursive,correct⟩ := h
  refine ⟨solver,recursive,?_⟩
  intro K _ _ X π I _ g D proper smooth integral closed nc line big
    R _ _ j _ base iso ne m n u w e α x z z' P Q input homogeneous cuts full code positive N
  have emb : IsClosedImmersion (prod.lift π g) := by
    rwa [Category.id_comp] at closed
  obtain ⟨aff,reg,gen,coords⟩ := patch_geometry π j x base full
  obtain ⟨out,mem,solved⟩ := correct input π g D proper smooth integral closed emb nc line big
    j base iso ne e α x P Q aff reg gen coords (rawBase_spec π) homogeneous
    (fun F _ a v _ => cuts F (Spec.preimage (a ≫ π)).hom (a (IsLocalRing.closedPoint F)) v)
    code positive N
  exact ⟨out,mem,singleton_of_prime π j base g e α x P Q N out solved⟩
end
end Q473Plus.Effect.Payload

