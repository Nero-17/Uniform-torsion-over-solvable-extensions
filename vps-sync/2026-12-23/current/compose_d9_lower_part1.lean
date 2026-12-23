import Mathlib

namespace Q473.LowerPart1

-- All fields are viewed inside Ω. The point sets use the same ambient
-- geometric point group X, so extension acts by subtype inclusion.
structure Witness (G M N Ω X R B : Type*) [Group G] [Group M] [Group N]
    [CommRing R] [Ring B] where
  g : ℕ
  d : ℕ
  ell : ℕ
  D : ℕ
  P : ℕ → ℕ → ℕ
  rho : G →* M
  modSq : M →* N
  fieldGroup : Subgroup G
  fieldDegree : ℕ
  layer : ℕ → Set Ω
  sol : Set Ω
  finiteOver : Set Ω → Prop
  generated : Ω → Set Ω
  points : Set Ω → Set X
  order : X → ℕ
  rank : ℕ
  gram : Matrix (Fin rank) (Fin rank) ℤ
  gramLocal : Matrix (Fin rank) (Fin rank) R
  swap : B
  coeff : ℕ → B
  terms : Finset ℕ

variable {G M N Ω X R B : Type*} [Group G] [Group M] [Group N]
  [CommRing R] [Ring B] (W : Witness G M N Ω X R B)

def U : Subgroup M := W.fieldGroup.map W.rho

def Depth : Prop :=
  W.fieldDegree ≤ W.d * W.ell ^ (2 * (2 * W.g)^2) ∧ U W ≤ W.modSq.ker

theorem s09_2340_1
    (field : W.fieldGroup = (W.modSq.comp W.rho).ker)
    (degree : W.fieldDegree ≤ W.d * W.ell ^ (2 * (2 * W.g)^2)) :
    Depth W := by
  refine ⟨degree, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
  rw [field] at hy
  exact hy

def Included (h : ℕ) : Prop :=
  W.layer h ⊆ W.sol ∧ W.points (W.layer h) ⊆ W.points W.sol

theorem s09_2353a_1 (h : ℕ)
    (finite : ∀ x ∈ W.layer h, W.finiteOver (W.generated x))
    (gen : ∀ x ∈ W.layer h, x ∈ W.generated x ∧ W.generated x ⊆ W.layer h)
    (solvable : ∀ E ⊆ W.layer h, W.finiteOver E → E ⊆ W.sol)
    (baseChange : Monotone W.points) : Included W h := by
  have incl : W.layer h ⊆ W.sol := by
    intro x hx
    exact solvable _ (gen x hx).2 (finite x hx) (gen x hx).1
  exact ⟨incl, baseChange incl⟩

def pointEmbedding (h : ℕ) (a : Included W h) :
    ↥(W.points (W.layer h)) ↪ ↥(W.points W.sol) where
  toFun x := ⟨x.val, a.2 x.property⟩
  inj' := by
    intro x y e
    exact Subtype.ext (congrArg (fun z : ↥(W.points W.sol) => z.val) e)

def TraceIdentity : Prop :=
  W.gram.det.natAbs ≤ W.D ∧
  W.gramLocal.det = (algebraMap ℤ R) W.gram.det ∧
  ∑ i ∈ W.terms, W.coeff i * W.swap ^ i = 0

-- The homological tensor operator, coefficients and trace basis are
-- transported together by the comparison maps, with no new basis choice.
theorem s09_2342_0 {C : Type*} [Ring C] (φ : C →+* B)
    (S : C) (F : ℕ → C)
    (bound : W.gram.det.natAbs ≤ W.D)
    (basis : W.gramLocal = W.gram.map (algebraMap ℤ R))
    (operator : W.swap = φ S) (coeffs : ∀ i, W.coeff i = φ (F i))
    (traceSwap : ∑ i ∈ W.terms, F i * S ^ i = 0) :
    TraceIdentity W := by
  refine ⟨bound, ?_, ?_⟩
  · rw [basis, RingHom.map_det]
    rfl
  · simpa only [operator, coeffs, map_sum, map_mul, map_pow, map_zero] using
      congrArg φ traceSwap

def PrimeSupport (h : ℕ) : Prop :=
  ∀ x ∈ W.points (W.layer h), W.order x ≠ 0 →
    ∀ q : ℕ, q.Prime → q ∣ W.order x → q ≤ W.P W.g W.d

theorem s09_2353b_1 (h : ℕ) (a : Included W h)
    (prime : ∀ y ∈ W.points W.sol, W.order y ≠ 0 →
      ∀ q : ℕ, q.Prime → q ∣ W.order y → q ≤ W.P W.g W.d) :
    PrimeSupport W h := by
  intro x hx ht q hq hd
  let y := pointEmbedding W h a ⟨x, hx⟩
  exact prime y.val y.property ht q hq hd

structure Prefix (h : ℕ) : Prop where
  depth : Depth W
  included : Included W h
  traceIdentity : TraceIdentity W
  support : PrimeSupport W h

theorem compose (h : ℕ)
    (field : W.fieldGroup = (W.modSq.comp W.rho).ker)
    (degree : W.fieldDegree ≤ W.d * W.ell ^ (2 * (2 * W.g)^2))
    (finite : ∀ x ∈ W.layer h, W.finiteOver (W.generated x))
    (gen : ∀ x ∈ W.layer h, x ∈ W.generated x ∧ W.generated x ⊆ W.layer h)
    (solvable : ∀ E ⊆ W.layer h, W.finiteOver E → E ⊆ W.sol)
    (baseChange : Monotone W.points) {C : Type*} [Ring C] (φ : C →+* B)
    (S : C) (F : ℕ → C)
    (bound : W.gram.det.natAbs ≤ W.D)
    (basis : W.gramLocal = W.gram.map (algebraMap ℤ R))
    (operator : W.swap = φ S) (coeffs : ∀ i, W.coeff i = φ (F i))
    (traceSwap : ∑ i ∈ W.terms, F i * S ^ i = 0)
    (prime : ∀ y ∈ W.points W.sol, W.order y ≠ 0 →
      ∀ q : ℕ, q.Prime → q ∣ W.order y → q ≤ W.P W.g W.d) :
    Prefix W h := by
  have hd := s09_2340_1 W field degree
  have hi := s09_2353a_1 W h finite gen solvable baseChange
  have ht := s09_2342_0 W φ S F bound basis operator coeffs traceSwap
  exact ⟨hd, hi, ht, s09_2353b_1 W h hi prime⟩

end Q473.LowerPart1
