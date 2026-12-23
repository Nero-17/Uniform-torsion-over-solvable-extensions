import Mathlib
import TowerGreenbergCatalog
import TowerDepthSource

-- Standalone interface lemmas from compose_d9_lower, omitting the witness argument.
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

end Q473.X2363
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank


open Q473.D9LowerPart3 Submodule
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

theorem uniform_member_bound {g d : ℕ} (_hg : 0 < g) (_hd : 0 < d) (theory : ∀ r, Decomposition r)
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (rank : ℕ → ℕ → ℕ) (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ a b, ∀ j : ProductEntry a b, ∃ k ≤ rank a b,
      ∃ E : Coordinates (1 : productOrder j) k, regularCoefficients E ∈ tables a b k)
    (estimate : ∀ k s, EuclideanVolumeEstimate k s)
    (h : ℕ) (ref : ∀ p : ℕ, [Fact p.Prime] → FreeLieReferences p) :
    let D := catalogDisc (rank g (d * 3 ^ ((2*g)^4))) (2*g) (tables g (d * 3 ^ ((2*g)^4)))
    let C := catalogDegree (fun a b => rank (2*a) b) (fun a b => tables (2*a) b)
    let P := Q473Plus.Lie.primeCutoff C D
    let e := greenbergPrimaryExponent theory C D
    let ps := primes P g d
    let B := ∏ p ∈ ps, p^(2*g*e g d h p)
    Q473.CE74.Product2363.run g (fun p => some (e g d h p))
      (Q473.X2363.enumerate (P g d)) 1 = some B ∧
    ∀ i : Member g d, BoundStatement i h B := by
  intro D C P e ps B
  constructor
  · rw [Q473.CE74.Product2363.invariant g (fun p => some (e g d h p)) (e g d h)
        (Q473.X2363.enumerate (P g d)) (Q473.X2363.enumerate_nodup _) (fun _ _ => rfl),
        one_mul, Q473.X2363.enumerate_exact]
    rfl
  intro i
  have support : ∀ x : LayerGroup i h, ∃ n : ℕ, n ≠ 0 ∧ n • x = 0 ∧ n.primeFactors ⊆ ps := by
    intro x
    have hn := (towerLayerMap_order_pos i h x).ne'
    refine ⟨addOrderOf x, hn, addOrderOf_nsmul_eq_zero x, ?_⟩
    intro q hm
    have hq := Nat.prime_of_mem_primeFactors hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), hq⟩
    by_contra hout
    have he : addOrderOf (towerLayerMap i h x) = addOrderOf x :=
      addOrderOf_injective _ (towerLayerMap_injective i h) x
    have hdiv : q ∣ addOrderOf (towerLayerMap i h x) := by rw [he]; exact (Nat.mem_primeFactors.mp hm).2.1
    have hpos : 0 < addOrderOf (towerLayerMap i h x) := by rw [he]; exact Nat.pos_of_ne_zero hn
    obtain ⟨z, hz, hne⟩ := Q473Plus.primeWitness hq hdiv hpos
    apply hne
    exact towerPrime7 (D := D) analytic ss poincare quotients
      (fun a b => rank (2*a) b) (fun a b => tables (2*a) b)
      (fun a b => coverage (2*a) b) estimate
      (fun j => catalog_member_disc analytic (coverage g (d * 3 ^ ((2*g)^4))) j)
      i q hq (fun hm => hout (towerPrimeSet_spec.mp hm).2) z hz
  have hp : ∀ p ∈ ps, Nat.Prime p := fun _ hmem => (Finset.mem_filter.mp hmem).2
  have stage := compose_d9_lower_part2 theory analytic ss poincare quotients rank tables
    coverage estimate i h ps hp ref
  have kill : ∀ p ∈ ps, ∀ x : LayerGroup i h, ∀ k : ℕ, (p^k) • x = 0 →
      (p^e g d h p) • x = 0 := by
    intro p hm x k hk
    exact congrArg Subtype.val ((stage p hm).2.2.2.2.2.1 ⟨x,k,hk⟩)
  have coord := fun p (hm : p ∈ ps) => layerKernelFin i h analytic p (e g d h p) (hp p hm)
  exact compose_d9_lower_part3 (fun _ : Unit => LayerGroup i h) P e g d h
    (fun _ => support) (fun _ => kill) (fun _ => coord)
    (fun _ _ => Q473.Primary2353.primary_embedding) ()

end
end Q473Plus.Effect.RankTables
