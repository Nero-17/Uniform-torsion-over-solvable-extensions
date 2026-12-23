import Mathlib
import TowerGreenbergCatalog
import TowerDepthSource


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

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open Q473Plus.Exact Q473Plus.Exact.Words
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank

theorem compose_d9_lower_part2 {g d : ℕ} (theory : ∀ r, Decomposition r)
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (rank : ℕ → ℕ → ℕ) (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ a b, ∀ j : ProductEntry a b, ∃ k ≤ rank a b,
      ∃ E : Coordinates (1 : productOrder j) k, regularCoefficients E ∈ tables a b k)
    (estimate : ∀ k s, EuclideanVolumeEstimate k s)
    (i : Member g d) (h : ℕ) (primes : Finset ℕ)
    (hp : ∀ p ∈ primes, Nat.Prime p)
    (ref : ∀ p : ℕ, [Fact p.Prime] → FreeLieReferences p) :
    let D := catalogDisc (rank g (d * 3 ^ ((2*g)^4))) (2*g) (tables g (d * 3 ^ ((2*g)^4)))
    let C := catalogDegree (fun a b => rank (2*a) b) (fun a b => tables (2*a) b)
    ∀ p, ∀ hmem : p ∈ primes,
    let hpInst : Fact p.Prime := ⟨hp p hmem⟩
    let uniform := analytic_from_geometric_uniformisation analytic
    let ρ := chosenHomology uniform.1 (g := g) (d := d)
    let T := chosenTorus uniform.1 (g := g) (d := d)
    let b := fun j => homologyCoordinates (T j).rank
    let free : ∀ j : Member g d, Module.Free ℤ (MemberOrder j) :=
      fun j => (endomorphismOrder_free_finite (ρ j) (T j).faithful).1
    let finite : ∀ j : Member g d, Module.Finite ℤ (MemberOrder j) :=
      fun j => (endomorphismOrder_free_finite (ρ j) (T j).faithful).2
    let E := fun j => torusFamily ρ T j p (b j)
    let S := fun j => Set.range (linComb (basisMatrices ρ b j) :
      (Fin (Module.finrank ℤ (MemberOrder j)) → ℤ_[p]) → Mat (2*g) p)
    let n := primaryDepth C D g d p
    let e := greenbergPrimaryExponent theory C D g d h p
    let X := ↥(i.variety.fieldTorsion (solvableLayer i.K h))
    let sand := ∀ j : Member g d, ∀ r, 1 ≤ r → r ≤ 2*g → Nearby.Sandwich (S j)
      (principalTwo p (2*g) (LayerCoordinates.representation (Gal j.K) (E j)).range)
      (p : ℤ_[p]) n (Nat.log p (C (2*g^2) (d*p^(2*(2*g)^2)))) r
    let frame := ∀ j : Member g d, ∀ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
      FiniteDimensional ℚ_[p] L → Module.finrank ℚ_[p] L ≤ 2*g →
      ∀ O : LocalIntegers p L, Nonempty (Nearby.SplitFrame O (S j) (Nat.log p D))
    sand ∧ frame ∧
      (Nat.log p D + Nat.log p (C (2*g^2) (d*p^(2*(2*g)^2))) < n) ∧
      (Primary g d p h e) ∧
      (∀ k : ℕ, ∀ x : X, addOrderOf x = p^k → k ≤ e) ∧
      (∀ x : ↥(primaryPart X p), (p^e) • x = 0) ∧
      Nonempty (↥(primaryPart X p) ↪ {x : X // (p^e) • x = 0}) := by
  intro D C p hmem hpInst uniform ρ T b free finite E S n e X sand frame
  let c : IntegralComparison := uniform.1.integral
  have hs : sand := by
    exact actual_sandwich ρ T b uniform.1 ss
        (finite_quotients_of_comparison (quotients_of_finite_etale quotients) (fun A => c.complex A))
        p (rank (2*(2*g^2)) (d*p^(2*(2*g)^2))) (tables _ _) (coverage _ _)
        (fun k _ => estimate k) (primaryDepth C D g d p)
        (lt_of_lt_of_le (by decide : 0 < 2) (primaryDepth_spec C D g d p).1)
  have hf : frame := by
    intro j L _ _ O
    have geo := analytic_decomposition_of_isogenies uniform.1
      (isogenyDecomposition_of_geometric analytic
        (fun K _ _ => simpleQuasiInverse (AlgebraicClosure K))
        (geometricIsogenyDecomposition poincare))
      (betti_realization_of_uniform_analytic uniform) g d
    let A := basisMatrices ρ b j
    exact Swap.actual_frame ρ b j (geo j) (Matrix.of fun s t => (A s * A t).trace)
      (fun _ _ => rfl) (member_gram_ne_zero j uniform.1 ss)
      (catalog_member_disc analytic (coverage g (d * 3 ^ ((2*g)^4))) j) L O
  have fixed : Primary g d p h e := greenberg_grid_primary theory C D h (ref p) E S hs hf
  have kill : ∀ x : ↥(primaryPart X p), (p^e) • x = 0 :=
    primary_field_layer fixed i.variety i.dimension i.degree i.nonCM
  refine ⟨hs, hf, (primaryDepth_spec C D g d p).2, fixed,
    towerDepth_of_primary (hp p hmem) fixed i, kill, ?_⟩
  refine ⟨⟨fun x => ⟨x.val, congrArg Subtype.val (kill x)⟩, ?_⟩⟩
  intro x y eq
  have hxy := congrArg (fun z : {x : X // (p^e) • x = 0} => z.val) eq
  exact Subtype.ext hxy

end Q473Plus.Effect.RankTables


namespace Q473.D9LowerPart3
open Submodule

def primes (P : ℕ → ℕ → ℕ) (g d : ℕ) :=
  (Finset.range (P g d + 1)).filter Nat.Prime

/-- W indexes the admissible A/K for the fixed g,d,h. All projections
below use exactly T w, the torsion over the height-h field of w. -/
theorem compose_d9_lower_part3 {W : Type*} (T : W → Type)
    [∀ w, AddCommGroup (T w)]
    (P : ℕ → ℕ → ℕ) (e : ℕ → ℕ → ℕ → ℕ → ℕ) (g d h : ℕ)
    (s09_2353b_1 : ∀ w, ∀ x : T w, ∃ n : ℕ, n ≠ 0 ∧ n • x = 0 ∧
      n.primeFactors ⊆ primes P g d)
    (s09_2348_1 : ∀ w, ∀ p ∈ primes P g d, ∀ x : T w, ∀ k : ℕ,
      (p^k) • x = 0 → (p^e g d h p) • x = 0)
    (s09_2353c_1 : ∀ w, ∀ p ∈ primes P g d,
      Nonempty (torsionBy ℤ (T w) ((p : ℤ)^e g d h p) ↪ Fin (p^(2*g*e g d h p))))
    (s09_2353d_0 : ∀ (A : Type) [AddCommGroup A] (S : Finset ℕ) (r : ℕ → ℕ),
      (∀ x : A, ∃ n : ℕ, n ≠ 0 ∧ n • x = 0 ∧ n.primeFactors ⊆ S) →
      (∀ p ∈ S, ∀ x : A, ∀ k : ℕ, (p^k) • x = 0 → (p^r p) • x = 0) →
      Nonempty (A ↪ ((p : S) → torsionBy ℤ A ((p.val : ℤ)^r p.val)))) :
    ∀ w, Finite (T w) ∧
      Nat.card (T w) ≤ ∏ p ∈ primes P g d, p^(2*g*e g d h p) := by
  classical
  intro w
  let S := primes P g d
  let size (p : ℕ) := p^(2*g*e g d h p)
  obtain ⟨decomp⟩ := s09_2353d_0 (T w) S (e g d h) (s09_2353b_1 w) (s09_2348_1 w)
  let coord (p : S) := Classical.choice (s09_2353c_1 w p.val p.property)
  let F : T w → ((p : S) → Fin (size p.val)) := fun x p => coord p (decomp x p)
  have inj : Function.Injective F := by
    intro x y eq
    apply decomp.injective
    funext p
    exact (coord p).injective (congrFun eq p)
  refine ⟨Finite.of_injective F inj, (Nat.card_le_card_of_injective F inj).trans_eq ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact Finset.prod_attach S size

end Q473.D9LowerPart3


namespace Q473.Primary2353
open Submodule
open scoped Function

/-- T is the torsion group over the fixed field. Both uniform bounds
use the same finite table S, including when it is empty. -/
theorem primary_embedding {T : Type} [AddCommGroup T] (S : Finset ℕ) (e : ℕ → ℕ)
    (support : ∀ x : T, ∃ n : ℕ, n ≠ 0 ∧ n • x = 0 ∧ n.primeFactors ⊆ S)
    (fixed : ∀ p ∈ S, ∀ x : T, ∀ k : ℕ, (p^k) • x = 0 → (p^e p) • x = 0) :
    Nonempty (T ↪ ((p : S) → torsionBy ℤ T ((p.val : ℤ)^e p.val))) := by
  classical
  let A := fun p : ℕ => torsionBy ℤ T ((p : ℤ)^e p)
  have decomp (x : T) : ∃ f : ∀ p, A p, ∑ p ∈ S, (f p : T) = x := by
    obtain ⟨n, hn, hx, hs⟩ := support x
    let q := fun p : ℕ => (p : ℤ)^n.factorization p
    have cop : (n.primeFactors : Set ℕ).Pairwise (IsCoprime on q) := by
      intro p hp r hr hpr
      apply Int.isCoprime_iff_nat_coprime.mpr
      simpa [q, Int.natAbs_pow] using
        ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hr)).mpr hpr).pow
            (n.factorization p) (n.factorization r)
    have prod : (∏ p ∈ n.primeFactors, q p) = (n : ℤ) := by
      unfold q
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
    have mem : x ∈ ⨆ p ∈ n.primeFactors, torsionBy ℤ T (q p) := by
      rw [iSup_torsionBy_eq_torsionBy_prod cop, prod, mem_torsionBy_iff]
      simpa using hx
    apply (mem_iSup_finset_iff_exists_sum (s := S) A x).mp
    suffices h : (⨆ p ∈ n.primeFactors, torsionBy ℤ T (q p)) ≤ ⨆ p ∈ S, A p from h mem
    refine iSup_le fun p => iSup_le fun hp => le_iSup₂_of_le p (hs hp) ?_
    intro y hy
    rw [mem_torsionBy_iff] at hy
    change y ∈ torsionBy ℤ T ((p : ℤ)^e p)
    rw [mem_torsionBy_iff]
    simpa only [← Nat.cast_pow, natCast_zsmul] using
      fixed p (hs hp) y (n.factorization p) (by
        simpa only [q, ← Nat.cast_pow, natCast_zsmul] using hy)
  choose f hf using decomp
  refine ⟨⟨fun x p => f x p.val, ?_⟩⟩
  intro x y h
  rw [← hf x, ← hf y]
  apply Finset.sum_congr rfl
  intro p hp
  exact congrArg Subtype.val (congrFun h ⟨p, hp⟩)

end Q473.Primary2353


namespace Q473.X2363

def primes (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter Nat.Prime

theorem mem_primes {n p : ℕ} : p ∈ primes n ↔ p ≤ n ∧ Nat.Prime p := by
  simp [primes, Nat.lt_succ_iff]

variable (P : ℕ → ℕ → ℕ) (Valid : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (solve : ∀ g d h p : ℕ, 0 < g → 0 < d → Nat.Prime p →
      {e : ℕ // Valid g d h p e})

def exponent (g d h : ℕ) (hg : 0 < g) (hd : 0 < d) (p : ℕ) : ℕ :=
  if hp : p ∈ primes (P g d) then
    (solve g d h p hg hd (mem_primes.mp hp).2).val
  else 0

theorem exponent_correct (g d h : ℕ) (hg : 0 < g) (hd : 0 < d)
    (p : ℕ) (hle : p ≤ P g d) (hp : Nat.Prime p) :
    Valid g d h p (exponent P Valid solve g d h hg hd p) := by
  have hm : p ∈ primes (P g d) := mem_primes.mpr ⟨hle, hp⟩
  rw [exponent, dif_pos hm]
  exact (solve g d h p hg hd (mem_primes.mp hm).2).property

def bound (g d h : ℕ) (hg : 0 < g) (hd : 0 < d) : ℕ :=
  ∏ p ∈ primes (P g d), p ^ (2 * g * exponent P Valid solve g d h hg hd p)

theorem bound_spec (g d h : ℕ) (hg : 0 < g) (hd : 0 < d) :
    ∃ e : ℕ → ℕ, (∀ p ∈ primes (P g d), Valid g d h p (e p)) ∧
      bound P Valid solve g d h hg hd =
        ∏ p ∈ primes (P g d), p ^ (2 * g * e p) := by
  refine ⟨exponent P Valid solve g d h hg hd, ?_, rfl⟩
  intro p hm
  exact exponent_correct P Valid solve g d h hg hd p
    (mem_primes.mp hm).1 (mem_primes.mp hm).2

end Q473.X2363

namespace Q473.CE74.Product2363

def run (g : ℕ) (program : ℕ → Option ℕ) : List ℕ → ℕ → Option ℕ
  | [], a => some a
  | p :: ps, a => (program p).bind fun e => run g program ps (a * p ^ (2 * g * e))

theorem invariant (g : ℕ) (program : ℕ → Option ℕ) (e : ℕ → ℕ)
    (ps : List ℕ) (nd : ps.Nodup)
    (ok : ∀ p ∈ ps, program p = some (e p)) (a : ℕ) :
    run g program ps a = some (a * ∏ p ∈ ps.toFinset, p ^ (2 * g * e p)) := by
  induction ps generalizing a with
  | nil => simp [run]
  | cons p ps ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    have hp : p ∉ ps.toFinset := by simpa using hn
    have htail : ∀ q ∈ ps, program q = some (e q) :=
      fun q hq => ok q (List.mem_cons_of_mem _ hq)
    rw [run, ok p (by simp)]
    change run g program ps (a * p ^ (2 * g * e p)) = _
    rw [ih ht htail,
      List.toFinset_cons, Finset.prod_insert hp, Nat.mul_assoc]

theorem bound (P : ℕ → ℕ → ℕ) (e : ℕ → ℕ → ℕ → ℕ → ℕ)
    (program : ℕ → ℕ → ℕ → ℕ → Option ℕ) (g d h : ℕ) (ps : List ℕ)
    (nd : ps.Nodup) (cover : ∀ p, p ∈ ps ↔ p.Prime ∧ p ≤ P g d)
    (ok : ∀ p ∈ ps, program g d h p = some (e g d h p)) :
    run g (program g d h) ps 1 =
      some (∏ p ∈ (Finset.range (P g d + 1)).filter Nat.Prime, p ^ (2 * g * e g d h p)) := by
  have eq : ps.toFinset = (Finset.range (P g d + 1)).filter Nat.Prime := by
    ext p
    simp [cover, Nat.lt_succ_iff, and_comm]
  rw [invariant g _ (e g d h) ps nd ok, one_mul, eq]

end Q473.CE74.Product2363


namespace Q473.X2363
open Q473.CE74.Product2363

def enumerate (n : ℕ) : List ℕ :=
  (List.range (n + 1)).filter (fun p => decide p.Prime)

theorem enumerate_exact (n : ℕ) : (enumerate n).toFinset = primes n := by
  ext p
  simp [enumerate, primes]

theorem enumerate_nodup (n : ℕ) : (enumerate n).Nodup :=
  List.nodup_range.filter _

variable (P : ℕ → ℕ → ℕ) (Valid : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (solve : ∀ g d h p : ℕ, 0 < g → 0 < d → Nat.Prime p →
      {e : ℕ // Valid g d h p e})

/-- The prime solver is called only on the enumerated primes. -/
def computeBound (g d h : ℕ) (hg : 0 < g) (hd : 0 < d) : Option ℕ :=
  run g (fun p => some (exponent P Valid solve g d h hg hd p))
    (enumerate (P g d)) 1

theorem computeBound_correct (g d h : ℕ) (hg : 0 < g) (hd : 0 < d) :
    computeBound P Valid solve g d h hg hd =
      some (Q473.X2363.bound P Valid solve g d h hg hd) ∧
    ∀ p ∈ enumerate (P g d), Valid g d h p (exponent P Valid solve g d h hg hd p) := by
  constructor
  · unfold computeBound
    rw [invariant g _ (exponent P Valid solve g d h hg hd) _ (enumerate_nodup _)
      (fun _ _ => rfl), one_mul, enumerate_exact]
    rfl
  · intro p hp
    have hm : p ∈ primes (P g d) := by
      rw [← enumerate_exact, List.mem_toFinset]
      exact hp
    exact exponent_correct P Valid solve g d h hg hd p
      (mem_primes.mp hm).1 (mem_primes.mp hm).2

theorem computeBound_empty (g d h : ℕ) (hg : 0 < g) (hd : 0 < d)
    (empty : primes (P g d) = ∅) :
    computeBound P Valid solve g d h hg hd = some 1 := by
  rw [(computeBound_correct P Valid solve g d h hg hd).1]
  simp [Q473.X2363.bound, empty]

end Q473.X2363

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank


open Q473.LowerPart1 Q473.D9LowerPart3 Submodule
noncomputable section

abbrev LayerGroup {g d : ℕ} (i : Member g d) (h : ℕ) :=
  ↥(i.variety.fieldTorsion (solvableLayer i.K h))

theorem layerKernelFin {g d : ℕ} (i : Member g d) (h : ℕ)
    (analytic : GeometricUniformisation) (p e : ℕ) (hp : Nat.Prime p) :
    Nonempty (torsionBy ℤ (LayerGroup i h) ((p : ℤ)^e) ↪ Fin (p^(2*g*e))) := by
  obtain ⟨ι, u, _⟩ := ((analytic_from_geometric_uniformisation analytic).1 i.K).1 i.variety
  obtain ⟨fin, size⟩ := i.variety.division_card_eq ι u (p^e) (pow_pos hp.pos _)
  rw [i.dimension, ← pow_mul, Nat.mul_comm e] at size
  letI : Finite ↥(division i.variety.Points (p^e)) := fin
  let coord := Finite.equivFinOfCardEq (α := ↥(division i.variety.Points (p^e))) size
  let f := (i.variety.toGeometric (solvableClosure i.K)).comp (towerLayerMap i h)
  have inj : Function.Injective f :=
    (i.variety.toGeometric_injective (solvableClosure i.K)).comp (towerLayerMap_injective i h)
  let j : torsionBy ℤ (LayerGroup i h) ((p : ℤ)^e) → ↥(division i.variety.Points (p^e)) :=
    fun x => ⟨f x.val, by
      have hz : x.val ∈ torsionBy ℤ (LayerGroup i h) ((p : ℤ)^e) := x.property
      rw [mem_torsionBy_iff] at hz
      have hk : (p^e) • x.val = 0 := by
        simpa only [← Nat.cast_pow, natCast_zsmul] using hz
      change (p^e) • f x.val = 0
      rw [← map_nsmul, hk, map_zero]⟩
  refine ⟨⟨fun x => coord (j x), ?_⟩⟩
  intro x y eq
  exact Subtype.ext (inj (congrArg Subtype.val (coord.injective eq)))

def BoundStatement {g d : ℕ} (i : Member g d) (h n : ℕ) : Prop :=
  Finite (LayerGroup i h) ∧ Nat.card (LayerGroup i h) ≤ n

theorem compose_d9_lower {g d : ℕ} (theory : ∀ r, Decomposition r)
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (rank : ℕ → ℕ → ℕ) (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ a b, ∀ j : ProductEntry a b, ∃ k ≤ rank a b,
      ∃ E : Coordinates (1 : productOrder j) k, regularCoefficients E ∈ tables a b k)
    (estimate : ∀ k s, EuclideanVolumeEstimate k s)
    (i : Member g d) (h : ℕ)
    (ref : ∀ p : ℕ, [Fact p.Prime] → FreeLieReferences p)
    {M N R B : Type*} [Group M] [Group N] [CommRing R] [Ring B]
    (W : Q473.LowerPart1.Witness (Gal i.K) M N (AlgebraicClosure i.K)
      (i.variety.fieldPoints (solvableClosure i.K)) R B)
    (wg : W.g = g) (wd : W.d = d)
    (wl : ∀ t, W.layer t = ↑(solvableLayer i.K t))
    (ws : W.sol = ↑(solvableClosure i.K))
    (wp : ∀ t, W.points (W.layer t) = Set.range (towerLayerMap i t))
    (wo : W.order = addOrderOf)
    (field : W.fieldGroup = (W.modSq.comp W.rho).ker)
    (degree : W.fieldDegree ≤ W.d * W.ell ^ (2 * (2 * W.g)^2))
    (finite : ∀ x ∈ W.layer h, W.finiteOver (W.generated x))
    (gen : ∀ x ∈ W.layer h, x ∈ W.generated x ∧ W.generated x ⊆ W.layer h)
    (baseChange : Monotone W.points) {Z : Type*} [Ring Z] (φ : Z →+* B)
    (S : Z) (F : ℕ → Z)
    (bound : W.gram.det.natAbs ≤ W.D)
    (basis : W.gramLocal = W.gram.map (algebraMap ℤ R))
    (operator : W.swap = φ S) (coeffs : ∀ i, W.coeff i = φ (F i))
    (traceSwap : ∑ i ∈ W.terms, F i * S ^ i = 0)
    (discEq : W.D = catalogDisc (rank g (d * 3 ^ ((2*g)^4))) (2*g)
      (tables g (d * 3 ^ ((2*g)^4))))
    (cutEq : W.P = Q473Plus.Lie.primeCutoff
      (catalogDegree (fun a b => rank (2*a) b) (fun a b => tables (2*a) b)) W.D) :
    let D := catalogDisc (rank g (d * 3 ^ ((2*g)^4))) (2*g) (tables g (d * 3 ^ ((2*g)^4)))
    let C := catalogDegree (fun a b => rank (2*a) b) (fun a b => tables (2*a) b)
    let e := greenbergPrimaryExponent theory C D
    let ps := primes W.P g d
    Prefix W h ∧
    (∀ p ∈ ps, Primary g d p h (e g d h p) ∧
      (∀ k : ℕ, ∀ x : LayerGroup i h, addOrderOf x = p^k → k ≤ e g d h p) ∧
      (∀ x : ↥(primaryPart (LayerGroup i h) p), (p^e g d h p) • x = 0) ∧
      Nonempty (torsionBy ℤ (LayerGroup i h) ((p : ℤ)^e g d h p) ↪ Fin (p^(2*g*e g d h p)))) ∧
    Q473.CE74.Product2363.run g (fun p => some (e g d h p))
      (Q473.X2363.enumerate (W.P g d)) 1 = some (∏ p ∈ ps, p^(2*g*e g d h p)) ∧
    BoundStatement i h (∏ p ∈ ps, p^(2*g*e g d h p)) := by
  intro D C e ps
  have cutoff : W.P = Q473Plus.Lie.primeCutoff C D := cutEq.trans (congrArg (Q473Plus.Lie.primeCutoff C) discEq)
  have prime : ∀ y ∈ W.points W.sol, W.order y ≠ 0 →
      ∀ q : ℕ, q.Prime → q ∣ W.order y → q ≤ W.P W.g W.d := by
    rw [wo, wg, wd, cutoff]
    intro y _ hy q hq hd
    by_contra hn
    obtain ⟨z, hz, hne⟩ := Q473Plus.primeWitness hq hd (Nat.pos_of_ne_zero hy)
    apply hne
    exact towerPrime7 (D := D) analytic ss poincare quotients
      (fun a b => rank (2*a) b) (fun a b => tables (2*a) b)
      (fun a b => coverage (2*a) b) estimate
      (fun j => catalog_member_disc analytic (coverage g (d * 3 ^ ((2*g)^4))) j)
      i q hq (fun hm => hn (towerPrimeSet_spec.mp hm).2) z hz
  have solvable : ∀ E ⊆ W.layer h, W.finiteOver E → E ⊆ W.sol := by
    intro E hE _ x hx
    rw [ws]
    rw [wl] at hE
    exact solvableLayer_le_solvableClosure i.K h (hE hx)
  have pre := Q473.LowerPart1.compose W h field degree finite gen solvable baseChange
    φ S F bound basis operator coeffs traceSwap prime
  have support : ∀ x : LayerGroup i h, ∃ n : ℕ, n ≠ 0 ∧ n • x = 0 ∧ n.primeFactors ⊆ ps := by
    intro x
    have hn := (towerLayerMap_order_pos i h x).ne'
    refine ⟨addOrderOf x, hn, addOrderOf_nsmul_eq_zero x, ?_⟩
    intro p hm
    have hp := Nat.prime_of_mem_primeFactors hm
    have hx : towerLayerMap i h x ∈ W.points (W.layer h) := by
      rw [wp]
      exact ⟨x, rfl⟩
    have he : W.order (towerLayerMap i h x) = addOrderOf x := by
      rw [wo]
      exact addOrderOf_injective _ (towerLayerMap_injective i h) x
    have hs := pre.support _ hx
    rw [he, wg, wd] at hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (hs hn p hp ((Nat.mem_primeFactors.mp hm).2.1))), hp⟩
  have hp : ∀ p ∈ ps, Nat.Prime p := fun _ hmem => (Finset.mem_filter.mp hmem).2
  have stage := compose_d9_lower_part2 theory analytic ss poincare quotients rank tables
    coverage estimate i h ps hp ref
  have kill : ∀ p ∈ ps, ∀ x : LayerGroup i h, ∀ k : ℕ, (p^k) • x = 0 →
      (p^e g d h p) • x = 0 := by
    intro p hm x k hk
    exact congrArg Subtype.val ((stage p hm).2.2.2.2.2.1 ⟨x,k,hk⟩)
  have coord := fun p (hm : p ∈ ps) => layerKernelFin i h analytic p (e g d h p) (hp p hm)
  refine ⟨pre, ?_, ?_, ?_⟩
  · intro p hm
    have out := (stage p hm).2.2.2
    exact ⟨out.1, out.2.1, out.2.2.1, coord p hm⟩
  · rw [Q473.CE74.Product2363.invariant g (fun p => some (e g d h p)) (e g d h) (Q473.X2363.enumerate (W.P g d))
        (Q473.X2363.enumerate_nodup _) (fun _ _ => rfl), one_mul, Q473.X2363.enumerate_exact]
    rfl
  · exact compose_d9_lower_part3 (fun _ : Unit => LayerGroup i h) W.P e g d h
      (fun _ => support) (fun _ => kill) (fun _ => coord)
      (fun _ _ => Q473.Primary2353.primary_embedding) ()

end
end Q473Plus.Effect.RankTables
