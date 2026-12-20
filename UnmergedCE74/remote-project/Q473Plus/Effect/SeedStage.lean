import Q473Plus.Effect.ChildRank
import Q473Plus.Effect.ProjectedQueryTest
import Q473Plus.Effect.LivePatch
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query MvPolynomial
variable {K : Type} [Field K] [Encodable K] [DecidableEq K]
    {R : Type} [CommRing R] [IsDomain R] [Algebra K R] {m : ℕ}
    (a : Ranked K) (n : ℕ) (D : ℕ → ℕ)
    (chart : Spec (CommRingCat.of R) ⟶ a.family.powers.W n)
    (x : Fin m → R) (E : List (Formula K (Fin m))) (rel : relations x E)

def seedFormula (i : ℕ) : Formula K (Fin m) :=
  (Encodable.decode i).getD (.coeff 0)

def seedValid (i : ℕ) := (livePatch x E rel (seedFormula i)).val

noncomputable def seedSet (i : ℕ) : ∀ j, Unit → Set ↥(a.family.powers.W j) :=
  Function.update (fun _ _ => ∅) n
    (fun _ => patchOpen chart (aeval x ((seedFormula i : Formula K (Fin m)).poly id)))

noncomputable def seedStage (i : ℕ) : Stage a n :=
  ⟨projectedSet (fun j => ⇑(a.family.powers.p j)) (seedSet a n chart x i) n (0,()),D⟩

theorem seedStage_top (i : ℕ) :
    (seedStage a n D chart x i).V n =
      patchOpen chart (aeval x ((seedFormula i : Formula K (Fin m)).poly id)) := by
  simp only [seedStage,projectedSet,projectedCodes_zero,imageSet,seedSet,Function.update_self]

theorem seedStage_encode (q : Formula K (Fin m)) :
    (seedStage a n D chart x (Encodable.encode q)).V n = patchOpen chart (aeval x (q.poly id)) ∧
    seedValid x E rel (Encodable.encode q) = (livePatch x E rel q).val := by
  have e : (seedFormula (Encodable.encode q) : Formula K (Fin m)) = q := by
    simp only [seedFormula,Encodable.encodek,Option.getD_some]
  rw [seedStage_top,seedValid,e]
  exact ⟨rfl,rfl⟩

theorem seedStage_valid [Smooth a.family.π] [IrreducibleSpace a.family.B] [IsOpenImmersion chart]
    (hr : 0 < a.r) (hd : 0 < a.d)
    (dim : topologicalKrullDim a.family.B ≤ a.d.pred)
    (bound : ∀ i < n, topologicalKrullDim (a.family.powers.W i) < D i)
    (irr : ∀ i < n, ∀ b, IrreducibleSpace ↥(a.family.powers.p i ⁻¹' {b}))
    (fib : ∀ i < n, ∀ b, topologicalKrullDim ↥(a.family.powers.p i ⁻¹' {b}) ≤ a.r.pred)
    (i : ℕ) (ok : seedValid x E rel i = true) :
    (seedStage a n D chart x i).Valid := by
  let U := seedSet a n chart x i
  have top : U n () = patchOpen chart (aeval x ((seedFormula i : Formula K (Fin m)).poly id)) :=
    by simp [U,seedSet]
  have op : IsOpen (U n ()) := top.symm ▸ patch_open chart _
  have ne : (U n ()).Nonempty := by
    rw [top]
    exact (livePatch_iff chart x E rel _).mp ok
  exact projected_valid a n a.r.pred a.d.pred (Nat.succ_pred_eq_of_pos hr).symm (Nat.succ_pred_eq_of_pos hd).symm dim D bound irr fib
    nextCode (fun j v => imageSet (W := fun k => ↥(a.family.powers.W k))
      (fun k => ⇑(a.family.powers.p k)) U v.1 j v.2)
    (nextCode_spec (W := fun k => ↥(a.family.powers.W k)) (fun k => ⇑(a.family.powers.p k)) U)
    (0,()) op ne
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

