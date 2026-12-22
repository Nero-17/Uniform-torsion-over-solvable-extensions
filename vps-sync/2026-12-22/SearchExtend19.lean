import SearchCode
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

namespace Q473Plus.Effect.FiniteProof.Extend19

variable {ι : Type} {K L : Type} [Field K] [Field L]

def coords (f : K →+* L) : (ι → K) ↪ (ι → L) where
  toFun x i := f (x i)
  inj' := by
    intro x y h
    funext i
    exact f.injective (congrFun h i)

theorem scalarEval (f : K →+* L) (p : MvPolynomial ι K) (x : ι → K) :
    MvPolynomial.eval (coords f x) (MvPolynomial.map f p) =
      f (MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, MvPolynomial.map_X, MvPolynomial.eval_X,
      map_mul, MvPolynomial.eval_X, map_mul]
    rfl

def satisfies (eqs neq : List (MvPolynomial ι K)) (x : ι → K) : Prop :=
  (∀ p ∈ eqs, MvPolynomial.eval x p = 0) ∧
  (∀ p ∈ neq, MvPolynomial.eval x p ≠ 0)

theorem preserve (f : K →+* L) (eqs neq : List (MvPolynomial ι K)) (x : ι → K)
    (h : satisfies eqs neq x) :
    satisfies (eqs.map (MvPolynomial.map f)) (neq.map (MvPolynomial.map f)) (coords f x) := by
  constructor
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    rw [scalarEval, h.1 p hp, map_zero]
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    rw [scalarEval]
    exact fun e => h.2 p hp (f.injective (e.trans (map_zero f).symm))

variable {α : Type}

theorem extendSample (occ : α → ℕ → Prop) (child : α)
    (f : K →+* L) (eqs neq : List (MvPolynomial ι K))
    (s : Finset (ι → K)) (hs : ∀ x ∈ s, satisfies eqs neq x)
    (record : ∀ t : Finset (ι → L), (∀ y ∈ t,
      satisfies (eqs.map (MvPolynomial.map f)) (neq.map (MvPolynomial.map f)) y) →
      occ child t.card) :
    sampleCheck occ s.card (.extend child) := by
  change occ child s.card
  have h := record (s.map (coords f)) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    exact preserve f eqs neq x (hs x hx))
  simpa only [Finset.card_map] using h

#print axioms extendSample
end Q473Plus.Effect.FiniteProof.Extend19
