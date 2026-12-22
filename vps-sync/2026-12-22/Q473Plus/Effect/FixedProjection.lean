import Q473Plus.Effect.FixedPower
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (P : Ranked K → Prop)

open CategoryTheory.Limits
theorem fixed_projection {Code : Type} (read : Subtype P → Code → Candidate (Subtype P))
    (checks : ∀ a : Subtype P, Option Code → ∀ n, ProjectionChecks P a n) (a : Subtype P)

    (n r d : ℕ) (hr : a.val.r = r+1) (hd : a.val.d = d+1)

    {L : Type} [Field L] (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    {Y T : Scheme.{0}}
    (j : Y ⟶ pullback (a.val.family.powers.q n ≫ a.val.family.t) f) [IsOpenImmersion j]
    (p : Y ⟶ T) [IsDominant p] (t : T ⟶ Spec (CommRingCat.of L))
    (compat : p ≫ t = j ≫ pullback.snd _ f)
    (Z : Set T) (closed : IsClosed Z) (proper : Zᶜ.Nonempty)
    (cover : ∀ y : Spec (CommRingCat.of L) ⟶ T, y ≫ t = 𝟙 _ →
      y (IsLocalRing.closedPoint L) ∈ Z)
    (c : Code) (b : Subtype P) (parts : Fin n → Subtype P)
    (decoded : read a c = .projection n b parts)
    (br : b.val.r = a.val.r) (bd : b.val.d = d)
    (fr : ∀ i, (parts i).val.r = r)
    (base : (checks a (some c) n).base b = true)
    (fib : ∀ i, (checks a (some c) n).fibre i (parts i) = true)
    (top : (checks a (some c) n).V n =
      pullback.fst (a.val.family.powers.q n ≫ a.val.family.t) f '' (j '' (p ⁻¹' Zᶜ))) :
    ∃ (i : Code) (m : ℕ) (x : Smaller (measure P) a) (y : Fin m → Smaller (measure P) a),
        read a i = .projection m x.val (fun k => (y k).val) ∧
        x.val.val.family = a.val.family.powers.basePart (checks a (some i) m).V ∧
        (∀ k, (y k).val.val.family = a.val.family.powers.fibrePart (checks a (some i) m).V k.val) ∧
        ∀ z : Spec (CommRingCat.of K) ⟶ a.val.family.powers.W m,
          z ≫ a.val.family.powers.q m ≫ a.val.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ (checks a (some i) m).V m := by
  have small : Prod.Lex (· < ·) (· < ·) (measure P b) (measure P a) := by
    unfold measure rank
    rw [br,bd,hd]
    exact Prod.Lex.right _ (Nat.lt_succ_self _)
  have smaller (i : Fin n) : Prod.Lex (· < ·) (· < ·) (measure P (parts i)) (measure P a) :=
    Prod.Lex.left _ _ (show (parts i).val.r < a.val.r by rw [fr,hr]; omega)
  refine ⟨c,n,⟨b,small⟩,fun i => ⟨parts i,smaller i⟩,decoded,
    ((checks a (some c) n).base_iff b).mp base,
    fun i => ((checks a (some c) n).fibre_iff i (parts i)).mp (fib i),?_⟩
  rw [top]
  exact (fixed_power_open _ f j p t compat Z closed proper cover).2.2
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
