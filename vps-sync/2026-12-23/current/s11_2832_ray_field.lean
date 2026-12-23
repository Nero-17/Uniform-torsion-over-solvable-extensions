import Q473Plus.Effect.ProjectiveFieldEnum
import Mathlib

namespace Q473Plus.Effect.Payload.Ray2832
open Atlas CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {k L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ}
set_option maxHeartbeats 2400000

def ray (k : Type) [Field k] [Algebra k L] (x : (Fin (n + 1)) → L) :
    MvPolynomial (Fin (n + 1)) k →ₐ[k] Polynomial L :=
  MvPolynomial.aeval (fun i => Polynomial.C (x i) * Polynomial.X)


abbrev I (k : Type) [Field k] [Algebra k L] (x : Fin (n + 1) → L) : Ideal (MvPolynomial (Fin (n + 1)) k) := RingHom.ker (ray k x)
instance prime (k : Type) [Field k] [Algebra k L] (x : Fin (n + 1) → L) : (I k x).IsPrime := RingHom.ker_isPrime (ray k x)
abbrev A (k : Type) [Field k] [Algebra k L] (x : Fin (n + 1) → L) := MvPolynomial (Fin (n + 1)) k ⧸ I k x
abbrev F (k : Type) [Field k] [Algebra k L] (x : Fin (n + 1) → L) := FractionRing (A k x)
abbrev D (L : Type) [Field L] := FractionRing (Polynomial L)

def q (k : Type) [Field k] [Algebra k L] (x : Fin (n + 1) → L) : A k x →ₐ[k] Polynomial L :=
  Ideal.Quotient.liftₐ (I k x) (ray k x) (fun _ h => h)

def p (k : Type) [Field k] [Algebra k L] (x : Fin (n + 1) → L) : A k x →ₐ[k] D L :=
  (IsScalarTower.toAlgHom k (Polynomial L) (D L)).comp (q k x)

lemma pinj (k : Type) [Field k] [Algebra k L] (x : Fin (n + 1) → L) : Function.Injective (p k x) :=
  (IsFractionRing.injective (Polynomial L) (D L)).comp
    (show Function.Injective (q k x) from (ray k x).toRingHom.kerLift_injective)

def emb (k : Type) [Field k] [Algebra k L] (x : Fin (n + 1) → L) : F k x →ₐ[k] D L :=
  { IsFractionRing.lift (K := F k x) (g := (p k x).toRingHom) (pinj k x) with
    commutes' := by
      intro r
      rw [IsScalarTower.algebraMap_apply k (A k x) (F k x)]
      refine Eq.trans ?_ ((p k x).commutes r)
      exact IsFractionRing.lift_algebraMap (K := F k x) (g := (p k x).toRingHom) (pinj k x) _ }

def coord (k : Type) [Field k] [Algebra k L] (x : Fin (n + 1) → L) (i : (Fin (n + 1))) : F k x :=
  algebraMap (A k x) _ (Ideal.Quotient.mk (I k x) (MvPolynomial.X i))

def B (k : Type) [Field k] [Algebra k L] (x : Fin (n + 1) → L) : IntermediateField k (F k x) :=
  IntermediateField.adjoin k {y | ∃ i j : (Fin (n + 1)), MvPolynomial.X j ∉ I k x ∧
    y = coord k x i / coord k x j}

def constMap (k : Type) [Field k] (L : Type) [Field L] [Algebra k L] : L →ₐ[k] D L :=
  (IsScalarTower.toAlgHom k (Polynomial L) (D L)).comp
    (IsScalarTower.toAlgHom k L (Polynomial L))

lemma image_coord (k : Type) [Field k] [Algebra k L] (x : Fin (n + 1) → L) (i : (Fin (n + 1))) :
    emb k x (coord k x i) = constMap k L (x i) *
      algebraMap (Polynomial L) (D L) Polynomial.X := by
  let a : A k x := Ideal.Quotient.mk (I k x) (MvPolynomial.X i)
  have h : emb k x (coord k x i) = p k x a :=
    IsFractionRing.lift_algebraMap (K := F k x) (g := (p k x).toRingHom) (pinj k x) a
  rw [h]
  change algebraMap (Polynomial L) (D L) (ray k x (MvPolynomial.X i)) =
    algebraMap (Polynomial L) (D L) (Polynomial.C (x i)) * _
  rw [← map_mul]
  simp [ray]

lemma image_ratio (k : Type) [Field k] [Algebra k L] (x : Fin (n + 1) → L) (i j : (Fin (n + 1))) :
    emb k x (coord k x i / coord k x j) = constMap k L (x i / x j) := by
  have ht : algebraMap (Polynomial L) (D L) Polynomial.X ≠ 0 := by
    intro hzero
    apply (Polynomial.X_ne_zero : (Polynomial.X : Polynomial L) ≠ 0)
    apply IsFractionRing.injective (Polynomial L) (D L)
    rw [map_zero, hzero]
  rw [map_div₀, image_coord, image_coord, map_div₀, mul_div_mul_right _ _ ht]

def restrictEmb (k : Type) [Field k] [Algebra k L] (x : Fin (n + 1) → L) : B k x →ₐ[k] D L := (emb k x).comp (B k x).val

lemma mem_ratio (k : Type) [Field k] [Algebra k L] (x : Fin (n + 1) → L) (j : (Fin (n + 1))) (hj : x j = 1) (i : (Fin (n + 1))) :
    coord k x i / coord k x j ∈ B k x := by
  unfold B
  refine IntermediateField.subset_adjoin k _ ?_
  refine ⟨i, j, ?_, rfl⟩
  change ray k x (MvPolynomial.X j) ≠ 0
  simp [ray, hj]

variable {x : Fin (n + 1) → L}
theorem transfer (j : (Fin (n + 1))) (hj : x j = 1)
    (gen : IntermediateField.adjoin k (Set.range x) = ⊤) :
    (restrictEmb k x).fieldRange = (constMap k L).fieldRange ∧
    ∃ e : B k x ≃ₐ[k] L, (∀ a : B k x, constMap k L (e a) = restrictEmb k x a) ∧
      ∀ i, e ⟨_, mem_ratio k x j hj i⟩ = x i := by
  have sub : B k x ≤ (constMap k L).fieldRange.comap (emb k x) := by
    unfold B
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, u, _, rfl⟩
    exact ⟨x i / x u, (image_ratio k x i u).symm⟩
  have rev : IntermediateField.adjoin k (Set.range x) ≤
      (restrictEmb k x).fieldRange.comap (constMap k L) := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    refine ⟨⟨_, mem_ratio k x j hj i⟩, ?_⟩
    change emb k x (coord k x i / coord k x j) = constMap k L (x i)
    rw [image_ratio, hj, div_one]
  rw [gen] at rev
  have eq : (restrictEmb k x).fieldRange = (constMap k L).fieldRange := by
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      exact sub a.property
    · rintro _ ⟨a, rfl⟩
      exact rev (show a ∈ (⊤ : IntermediateField k L) from trivial)
  let f : B k x →ₐ[k] (constMap k L).fieldRange :=
    { toFun := fun a => ⟨restrictEmb k x a, sub a.property⟩
      map_zero' := Subtype.ext (map_zero (restrictEmb k x))
      map_one' := Subtype.ext (map_one (restrictEmb k x))
      map_add' := fun a b => Subtype.ext (map_add (restrictEmb k x) a b)
      map_mul' := fun a b => Subtype.ext (map_mul (restrictEmb k x) a b)
      commutes' := fun r => Subtype.ext ((restrictEmb k x).commutes r) }
  have onto : Function.Surjective f := by
    intro a
    obtain ⟨b,hb⟩ := (show a.val ∈ (restrictEmb k x).fieldRange by rw [eq]; exact a.property)
    exact ⟨b, Subtype.ext hb⟩
  let u := AlgEquiv.ofInjectiveField (constMap k L)
  let e := (AlgEquiv.ofBijective f ⟨f.injective, onto⟩).trans u.symm
  have he (a : B k x) : constMap k L (e a) = restrictEmb k x a :=
    congrArg Subtype.val (u.apply_symm_apply (f a))
  refine ⟨eq, e, he, fun i => (constMap k L).injective ?_⟩
  change constMap k L (e ⟨_, mem_ratio k x j hj i⟩) = constMap k L (x i)
  rw [he]
  change emb k x (coord k x i / coord k x j) = constMap k L (x i)
  rw [image_ratio, hj, div_one]

variable {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of k)) (g : X ⟶ projective (Fin (n + 1)))
    [IsClosedImmersion (prod.lift π g)] (j : live g)

lemma pivot : genericRatios g j j.val = 1 := by
  change ratioGeneric g j j = 1
  rw [projective_ratios]
  exact div_self (pivots g j).ne_zero

theorem ray_field :
    letI := baseField π
    let y := genericRatios g j
    (restrictEmb k y).fieldRange = (constMap k X.functionField).fieldRange ∧
    ∃ e : B k y ≃ₐ[k] X.functionField,
      (∀ a : B k y, constMap k X.functionField (e a) = restrictEmb k y a) ∧
      ∀ i, e ⟨_, mem_ratio k y j.val (pivot g j) i⟩ = y i := by
  letI := baseField π
  exact transfer (k := k) (x := genericRatios g j) j.val (pivot g j)
    (projective_field_generated π g (Equiv.refl _) j)

end
end Q473Plus.Effect.Payload.Ray2832
