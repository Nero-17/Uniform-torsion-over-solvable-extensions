import AtlasLocalFork
import CommonPlannedFieldCount

namespace Q473Plus.Effect.FiniteProof.Strat22
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
variable {K : Type} [Field K]

def Good (G : GeometricFamily K) : Prop :=
  ∃ a : Ranked K, a.family = G ∧ AtlasLocal a

def HasFibre (G : GeometricFamily K) (r : ℕ) : Prop :=
  ∃ a : Ranked K, a.family = G ∧ AtlasLocal a ∧ a.r = r

def HasBase (G : GeometricFamily K) (d : ℕ) : Prop :=
  ∃ a : Ranked K, a.family = G ∧ AtlasLocal a ∧ a.d = d

theorem Good.fibres {G : GeometricFamily K} (h : Good G) : ∃ r, HasFibre G r := by
  obtain ⟨a,e,t⟩ := h
  exact ⟨a.r,a,e,t,rfl⟩

theorem Good.bases {G : GeometricFamily K} (h : Good G) : ∃ d, HasBase G d := by
  obtain ⟨a,e,t⟩ := h
  exact ⟨a.d,a,e,t,rfl⟩

noncomputable def size (G : GeometricFamily K) : ℕ × ℕ := by
  classical
  exact if h : Good G then (Nat.find h.fibres,Nat.find h.bases) else (0,0)

theorem least {G : GeometricFamily K} (a : Ranked K) (e : a.family = G)
    (t : AtlasLocal a) : (size G).1 ≤ a.r ∧ (size G).2 ≤ a.d := by
  classical
  have h : Good G := ⟨a,e,t⟩
  rw [size,dif_pos h]
  exact ⟨Nat.find_min' h.fibres ⟨a,e,t,rfl⟩, Nat.find_min' h.bases ⟨a,e,t,rfl⟩⟩

theorem attained {G : GeometricFamily K} (h : Good G) :
    ∃ a : Ranked K, a.family = G ∧ AtlasLocal a ∧ a.rank = size G := by
  classical
  rw [size,dif_pos h]
  obtain ⟨⟨A,r,d,bd,fd⟩,e,t,eq⟩ := Nat.find_spec h.fibres
  obtain ⟨⟨B,s,b,bb,fb⟩,e',u,eq'⟩ := Nat.find_spec h.bases
  change A = G at e
  change B = G at e'
  subst A
  subst B
  exact ⟨⟨G,r,b,bb,fd⟩,rfl,⟨t.good,t.t,t.π,t.compact,t.compactBase,t.base,t.total,u.dim⟩,
    Prod.ext eq eq'⟩

theorem smaller {G H : GeometricFamily K} {a : Ranked K} (p : a.rank = size G)
    (b : Smaller Ranked.rank a) (e : b.val.family = H) (t : AtlasLocal b.val) :
    Good H ∧ Prod.Lex (· < ·) (· < ·) (size H) (size G) := by
  obtain ⟨h₁,h₂⟩ := least b.val e t
  refine ⟨⟨_,e,t⟩,?_⟩
  rw [← p]
  have drop := b.property
  have combine {x y z : ℕ × ℕ} (i : x.1 ≤ y.1) (j : x.2 ≤ y.2)
      (k : Prod.Lex (· < ·) (· < ·) y z) : Prod.Lex (· < ·) (· < ·) x z := by
    cases k with
    | left _ _ h => exact Prod.Lex.left _ _ (lt_of_le_of_lt i h)
    | right _ h => exact rankDrops i (lt_of_le_of_lt j h)
  exact combine (y := b.val.rank) h₁ h₂ drop

#print axioms attained
#print axioms smaller
end Q473Plus.Effect.FiniteProof.Strat22
