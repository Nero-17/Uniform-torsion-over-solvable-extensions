import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u v
noncomputable section
namespace Q473.RelativeOperation1240

variable {A S B : Scheme.{u}} (p : A ⟶ S) (j : B ⟶ S)

abbrev base := pullback.fst p p ≫ p
abbrev q := pullback.snd p j

def left : pullback (base p) j ⟶ pullback p j :=
  pullback.lift (pullback.fst (base p) j ≫ pullback.fst p p)
    (pullback.snd (base p) j) (by rw [Category.assoc]; exact pullback.condition)

def right : pullback (base p) j ⟶ pullback p j :=
  pullback.lift (pullback.fst (base p) j ≫ pullback.snd p p)
    (pullback.snd (base p) j) (by
      rw [Category.assoc, ← pullback.condition (f := p) (g := p)]
      exact pullback.condition)

def localize : pullback (base p) j ⟶ pullback (q p j) (q p j) :=
  pullback.lift (left p j) (right p j) (by simp [left, right, q])

def forgetPair : pullback (q p j) (q p j) ⟶ pullback p p :=
  pullback.lift (pullback.fst (q p j) (q p j) ≫ pullback.fst p j)
    (pullback.snd (q p j) (q p j) ≫ pullback.fst p j) (by
      simp only [Category.assoc, pullback.condition (f := p) (g := j)]
      exact pullback.condition_assoc j)

def globalize : pullback (q p j) (q p j) ⟶ pullback (base p) j :=
  pullback.lift (forgetPair p j) (base (q p j)) (by
    simp [forgetPair, base, q, pullback.condition (f := p) (g := j)])

def comparison : pullback (base p) j ≅ pullback (q p j) (q p j) where
  hom := localize p j
  inv := globalize p j
  hom_inv_id := by
    apply pullback.hom_ext
    · apply pullback.hom_ext <;>
        simp [globalize, forgetPair, localize, left, right]
    · simp [globalize, base, localize, left, q]
  inv_hom_id := by
    apply pullback.hom_ext
    · apply pullback.hom_ext <;>
        simp [globalize, forgetPair, localize, left, base, q]
    · apply pullback.hom_ext
      · simp [globalize, forgetPair, localize, right]
      · simp [globalize, localize, right, base, q, pullback.condition]

variable (U : Scheme.OpenCover.{v} S)
  (m : ∀ i : U.I₀, pullback (q p (U.f i)) (q p (U.f i)) ⟶ pullback p (U.f i))

def piece (i : U.I₀) : (U.pullback₁ (base p)).X i ⟶ A :=
  (comparison p (U.f i)).hom ≫ m i ≫ pullback.fst p (U.f i)

set_option backward.isDefEq.respectTransparency false in
theorem glue
    (hOver : ∀ i, m i ≫ q p (U.f i) = base (q p (U.f i)))
    (agree : ∀ i k, pullback.fst ((U.pullback₁ (base p)).f i)
        ((U.pullback₁ (base p)).f k) ≫ piece p U m i =
      pullback.snd _ _ ≫ piece p U m k) :
    ∃! M : pullback p p ⟶ A, M ≫ p = base p ∧
      ∀ i, forgetPair p (U.f i) ≫ M = m i ≫ pullback.fst p (U.f i) := by
  let V := U.pullback₁ (base p)
  let M := V.glueMorphisms (piece p U m) agree
  have res (i : U.I₀) : pullback.fst (base p) (U.f i) ≫ M = piece p U m i :=
    by
      change V.f i ≫ V.glueMorphisms (piece p U m) agree = piece p U m i
      simp
  refine ⟨M, ⟨?_, ?_⟩, ?_⟩
  · apply V.hom_ext
    intro i
    change pullback.fst (base p) (U.f i) ≫ M ≫ p = _
    rw [← Category.assoc, res, piece, Category.assoc, Category.assoc,
      pullback.condition (f := p) (g := U.f i)]
    change (comparison p (U.f i)).hom ≫ m i ≫ q p (U.f i) ≫ U.f i = _
    rw [← Category.assoc (m i), hOver i]
    change localize p (U.f i) ≫ base (q p (U.f i)) ≫ U.f i =
      pullback.fst (base p) (U.f i) ≫ base p
    rw [pullback.condition (f := base p) (g := U.f i)]
    simp [localize, base, left, q]
  · intro i
    have e : (comparison p (U.f i)).inv ≫ pullback.fst (base p) (U.f i) =
        forgetPair p (U.f i) := by simp [comparison, globalize]
    rw [← e, Category.assoc, res, piece, Iso.inv_hom_id_assoc]
  · rintro N ⟨_, hN⟩
    apply V.hom_ext
    intro i
    have e : (comparison p (U.f i)).hom ≫ forgetPair p (U.f i) =
        pullback.fst (base p) (U.f i) := by
      apply pullback.hom_ext <;> simp [comparison, localize, forgetPair, left, right]
    change pullback.fst (base p) (U.f i) ≫ N = pullback.fst (base p) (U.f i) ≫ M
    rw [res, ← e, Category.assoc, hN, piece]

#print axioms glue
end Q473.RelativeOperation1240
