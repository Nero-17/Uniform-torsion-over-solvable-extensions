import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Q473Plus.Effect.ComputedDegree
import Q473Plus.Effect.ShortBasisCatalog
namespace Q473Plus.Effect.RankTables
open Submodule
theorem independent_subfamily {R : Type} [Ring R] {m : ℕ} (v : Fin m → R)
    (full : ∀ x : R, ∃ n : ℤ, n ≠ 0 ∧ ∃ c : Fin m → ℤ, n • x = ∑ i, c i • v i) :
    ∃ k : ℕ, k ≤ m ∧ ∃ u : Fin k → Fin m,
      (∀ c : Fin k → ℤ, (∑ i, c i • v (u i)) = 0 → c = 0) ∧
      (∀ x : R, ∃ n : ℤ, n ≠ 0 ∧ ∃ c : Fin k → ℤ, n • x = ∑ i, c i • v (u i)) := by
  classical
  obtain ⟨s,hs,h⟩ := exists_maximal_linearIndepOn ℤ v
  let e := (Fintype.equivFin s).symm
  let u := fun j => (e j).val
  refine ⟨Fintype.card s,by simpa using Fintype.card_le_of_injective (Subtype.val : s → Fin m) Subtype.val_injective,u,?_,?_⟩
  · have lin : LinearIndependent ℤ (fun i => v (u i)) := hs.linearIndependent.comp e e.injective
    intro c hc
    exact funext (Fintype.linearIndependent_iff.mp lin c hc)
  have gen (i : Fin m) : ∃ a : ℤ, a ≠ 0 ∧ a • v i ∈ span ℤ (v '' s) := by
    by_cases hi : i ∈ s
    · exact ⟨1,one_ne_zero,smul_mem _ 1 (subset_span ⟨i,hi,rfl⟩)⟩
    exact h i hi
  choose a ha hv using gen
  have eq : Set.range (fun j => v (u j)) = v '' s := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨_,(e j).property,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
      exact ⟨j,by simp [u,hj]⟩
  intro x
  obtain ⟨n,hn,c,hc⟩ := full x
  refine ⟨(∏ i, a i)*n,mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ha i) hn,?_⟩
  have mem : ((∏ i, a i)*n) • x ∈ span ℤ (Set.range fun j => v (u j)) := by
    rw [eq,mul_smul,hc,Finset.smul_sum]
    apply Submodule.sum_mem
    intro i hi
    rw [smul_comm,← Finset.prod_erase_mul _ _ hi,mul_smul]
    exact smul_mem _ _ (smul_mem _ _ (hv i))
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp mem
  exact ⟨b,hb.symm⟩
end Q473Plus.Effect.RankTables

namespace Q473Plus.Effect.CornerTransport
open Matrix
variable {R S : Type*} [Ring R] [Ring S] {e : R} {r k : ℕ}
variable (E : Coordinates e r) (ι : S →+ R)

def leftOperator (x : S) : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ) where
  toFun v := E.encode (ι x * E.decode v)
  map_add' v w := by rw [map_add,mul_add,map_add]
  map_smul' n v := by
    change E.encode (ι x * E.decode (n • v)) = n • E.encode (ι x * E.decode v)
    rw [map_zsmul,mul_smul_comm,map_zsmul]

def leftMatrices : S →+ Matrix (Fin r) (Fin r) ℤ where
  toFun x := (leftOperator E ι x).toMatrix'
  map_zero' := by
    apply Matrix.toLin'.injective
    ext v
    simp [leftOperator]
  map_add' x y := by
    apply Matrix.toLin'.injective
    ext v
    simp [leftOperator,add_mul]

theorem left_apply (x : S) (v : Fin r → ℤ) :
    leftMatrices E ι x *ᵥ v = E.encode (ι x * E.decode v) :=
  LinearMap.toMatrix'_mulVec _ _

theorem left_description (mul : ∀ x y, ι (x*y) = ι x * ι y)
    (unit : ι 1 = e) (inj : Function.Injective ι)
    (onto : ∀ x : R, e*x*e = x → ∃ y, ι y = x)
    (b : Fin k → R) (basis : ∀ z : R, ∃ v : Fin k → ℤ, z = ∑ i, v i • b i) :
    Function.Injective (leftMatrices E ι) ∧
    (∀ x y, leftMatrices E ι (x*y) = leftMatrices E ι x * leftMatrices E ι y) ∧
    ∀ X, (∃ x, leftMatrices E ι x = X) ↔ ∀ i, X * E.action (b i) = E.action (b i) * X := by
  have l (x : S) : e * ι x = ι x := by rw [← unit,← mul,one_mul]
  have rgt (x : S) : ι x * e = ι x := by rw [← unit,← mul,mul_one]
  have dec (x : S) (v : Fin r → ℤ) :
      E.decode (leftMatrices E ι x *ᵥ v) = ι x * E.decode v := by
    rw [left_apply,E.project,← mul_assoc,l]
  have di : Function.Injective E.decode := Function.LeftInverse.injective E.roundtrip
  refine ⟨?_,?_,?_⟩
  · intro x y h
    have a := dec x (E.encode 1)
    rw [h,dec,E.project,mul_one,rgt,rgt] at a
    exact inj a.symm
  · intro x y
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    apply di
    simp only [Matrix.toLin'_apply,← mulVec_mulVec,dec,mul,mul_assoc]
  · intro X
    constructor
    · rintro ⟨x,rfl⟩ i
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      apply di
      simp only [Matrix.toLin'_apply,← mulVec_mulVec,dec,E.right,mul_assoc]
    · intro h
      obtain ⟨ev,hx⟩ := CornerEvaluation.evaluate e e (transfer E E X)
        (transfer_right E E X (extend_action E E b basis X h)) (transfer_source E E X)
        (fun _ => fixed E _)
      obtain ⟨x,eq⟩ := onto _ hx
      refine ⟨x,?_⟩
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      apply di
      rw [Matrix.toLin'_apply,Matrix.toLin'_apply,dec,eq,← ev]
      unfold transfer
      rw [E.roundtrip]
end Q473Plus.Effect.CornerTransport

namespace Q473Plus.Effect.RankTables
open Matrix CornerTransport
variable {S : Type*} [Ring S] {r m : ℕ}
abbrev SquareInt (r : ℕ) := Matrix (Fin r) (Fin r) ℤ

def entryPair (X Y : SquareInt r) : ℤ := ∑ i, ∑ j, X i j * Y i j

def pullPair (F : S →+ SquareInt r) : S →+ S →+ ℤ where
  toFun x := {
    toFun := fun y => entryPair (F x) (F y)
    map_zero' := by simp [entryPair]
    map_add' := fun a b => by simp [entryPair,mul_add,Finset.sum_add_distrib] }
  map_zero' := by ext; simp [entryPair]
  map_add' := by intros; ext; simp [entryPair,add_mul,Finset.sum_add_distrib]

theorem pullPair_pos (F : S →+ SquareInt r) (inj : Function.Injective F)
    (x : S) (h : pullPair F x x = 0) : x = 0 := by
  apply inj
  rw [map_zero]
  change ∑ i, ∑ j, F x i j * F x i j = 0 at h
  have hh := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => mul_self_nonneg (F x i j)))).mp h
  ext i j
  have a := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_self_nonneg (F x i j))).mp (hh i (Finset.mem_univ _)) j (Finset.mem_univ _)
  exact mul_self_eq_zero.mp a

def pairHeight (v : Fin m → SquareInt r) :=
  Finset.univ.sup fun i => Finset.univ.sup fun j => (entryPair (v i) (v j)).natAbs

def tripleHeight (v : Fin m → SquareInt r) :=
  Finset.univ.sup fun i => Finset.univ.sup fun j =>
    Finset.univ.sup fun k => (entryPair (v i) (v j * v k)).natAbs

theorem pair_le (v : Fin m → SquareInt r) (i j : Fin m) :
    |entryPair (v i) (v j)| ≤ (pairHeight v : ℤ) := by
  rw [← Int.natCast_natAbs]
  apply Int.ofNat_le.mpr
  exact Finset.le_sup_of_le (Finset.mem_univ i) (Finset.le_sup (f := fun t => (entryPair (v i) (v t)).natAbs) (Finset.mem_univ j))

theorem triple_le (v : Fin m → SquareInt r) (i j k : Fin m) :
    |entryPair (v i) (v j * v k)| ≤ (tripleHeight v : ℤ) := by
  rw [← Int.natCast_natAbs]
  apply Int.ofNat_le.mpr
  exact Finset.le_sup_of_le (Finset.mem_univ i) (Finset.le_sup_of_le (Finset.mem_univ j)
    (Finset.le_sup (f := fun t => (entryPair (v i) (v j * v t)).natAbs) (Finset.mem_univ k)))
end Q473Plus.Effect.RankTables

namespace Q473Plus.Effect.RankTables
open Matrix CornerTransport
variable {R : Type*} [Ring R] {S : Type} [Ring S] {r k : ℕ}

def centralizerTables (A : Fin k → SquareInt r) : Finset (Σ n, ProductTable n) :=
  let v := (HomGenerators.table A A).maps
  (Finset.range (r*r+1)).sigma (computedCatalog (pairHeight v) (tripleHeight v))

theorem centralizer_cover (A : Fin k → SquareInt r) (F : S →+ SquareInt r)
    (inj : Function.Injective F) (mul : ∀ x y, F (x*y) = F x * F y)
    (image : ∀ X, (∃ x, F x = X) ↔ ∀ i, X * A i = A i * X) :
    ∃ n : ℕ, ∃ D : Coordinates (1 : S) n, ⟨n, regularCoefficients D⟩ ∈ centralizerTables A := by
  let v := (HomGenerators.table A A).maps
  have lift (i : Fin (r*r)) : ∃ x, F x = v i :=
    (image _).mpr fun j => HomGenerators.intertwines A A j i
  choose w hw using lift
  have full (x : S) : ∃ a : ℤ, a ≠ 0 ∧ ∃ c : Fin (r*r) → ℤ, a • x = ∑ i, c i • w i := by
    obtain ⟨c,a,ha,h⟩ := HomGenerators.spans A A (F x) ((image _).mp ⟨x,rfl⟩)
    refine ⟨a,ha,c,inj ?_⟩
    simp only [map_zsmul,map_sum,hw]
    exact h.symm
  obtain ⟨n,hn,u,ind,span⟩ := independent_subfamily w full
  let b := fun i => w (u i)
  have mono := pairing_inj (pullPair F) b (pullPair_pos F inj) span
  obtain ⟨D,hD⟩ := computed_cover b _ mono (pairHeight v) (tripleHeight v)
    (pairing_det _ b mono ind) (by
      intro i t
      change |entryPair (F (w (u i))) (F (w (u t)))| ≤ _
      rw [hw,hw]
      exact pair_le v _ _) (by
      intro q l t
      change |entryPair (F (w (u l))) (F (w (u t) * w (u q)))| ≤ _
      rw [mul,hw,hw,hw]
      exact triple_le v _ _ _)
  exact ⟨n,D,Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn),hD⟩⟩

def unpolarizedTables (blocks : List ActionLists.Block) : Finset (Σ n, ProductTable n) :=
  (blocks.flatMap fun block => block.actions.map centralizerTables).toFinset.biUnion id

theorem unpolarized_cover {blocks : List ActionLists.Block} {block : ActionLists.Block}
    (hb : block ∈ blocks) {e : R} (E : Coordinates e block.rank)
    (b : Fin block.arity → R) (basis : ∀ z : R, ∃ v : Fin block.arity → ℤ, z = ∑ i, v i • b i)
    (mem : E.action ∘ b ∈ block.actions)
    (ι : S →+ R) (mul : ∀ x y, ι (x*y) = ι x * ι y)
    (unit : ι 1 = e) (inj : Function.Injective ι)
    (onto : ∀ x : R, e*x*e = x → ∃ y, ι y = x) :
    ∃ n : ℕ, ∃ D : Coordinates (1 : S) n, ⟨n, regularCoefficients D⟩ ∈ unpolarizedTables blocks := by
  obtain ⟨mono,comp,range⟩ := left_description E ι mul unit inj onto b basis
  obtain ⟨n,D,hD⟩ := centralizer_cover (E.action ∘ b) (leftMatrices E ι) mono comp range
  exact ⟨n,D,Finset.mem_biUnion.mpr ⟨centralizerTables (E.action ∘ b),
    List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨block,hb,List.mem_map.mpr
      ⟨E.action ∘ b,mem,rfl⟩⟩),hD⟩⟩
end Q473Plus.Effect.RankTables

namespace Q473Plus.Effect.RankTables
open Matrix CornerTransport MulOpposite
variable {R : Type*} [Ring R] {S : Type} [Ring S] {k : ℕ}

def cornersOfTable (T : ProductTable k) : Finset (Σ n, ProductTable n) :=
  if h : (tableTrace T).det.natAbs = 0 then ∅ else
    letI : NeZero (tableTrace T).det.natAbs := ⟨h⟩
    unpolarizedTables (blocks k (tableBound T) (tableTrace T).det.natAbs k)

def cornerCatalog (rankCap : ℕ) (catalog : (s : ℕ) → Finset (ProductTable s)) :
    Finset (Σ n, ProductTable n) :=
  (Finset.range (rankCap+1)).biUnion fun s => (catalog s).biUnion cornersOfTable

theorem corner_catalog_cover {e : R} (he : e * e = e)
    (D : Coordinates (1 : R) k) (rankCap : ℕ) (hs : k ≤ rankCap)
    (catalog : (s : ℕ) → Finset (ProductTable s)) (mem : regularCoefficients D ∈ catalog k)
    (regular : (tableTrace (regularCoefficients D)).det ≠ 0)
    (estimate : ∀ s, EuclideanVolumeEstimate k s)
    (ι : S →+ R) (mul : ∀ x y, ι (x*y) = ι x * ι y)
    (unit : ι 1 = e) (inj : Function.Injective ι)
    (onto : ∀ x : R, e*x*e = x → ∃ y, ι y = x) :
    ∃ n : ℕ, ∃ F : Coordinates (1 : S) n, ⟨n, regularCoefficients F⟩ ∈ cornerCatalog rankCap catalog := by
  let Δ := (tableTrace (regularCoefficients D)).det.natAbs
  have nz : Δ ≠ 0 := Int.natAbs_ne_zero.mpr regular
  let : NeZero Δ := ⟨nz⟩
  let C := tableBound (regularCoefficients D)
  have hd : (TraceDual.gram (op ∘ basisElement D) (oppositeTrace D)).det.natAbs = Δ := by
    rw [← tableTrace_eq]
  have expansion (z : Rᵐᵒᵖ) : ∃ v : Fin k → ℤ, z = ∑ i, v i • (op ∘ basisElement D) i := by
    obtain ⟨v,hv⟩ := basis_expansion D z.unop
    refine ⟨v,unop_injective ?_⟩
    simpa [Function.comp_def, -zsmul_eq_mul] using hv
  have mult (j i : Fin k) : (op ∘ basisElement D) j * (op ∘ basisElement D) i =
      ∑ t, regularCoefficients D j t i • (op ∘ basisElement D) t := by
    apply unop_injective
    simpa [Function.comp_def, -zsmul_eq_mul] using regular_multiplication D j i
  obtain ⟨hr,left⟩ := ideal_basis_rank D e
  let r := Module.finrank ℤ (ideal e)
  have realization : ∃ Y ∈ tables k C Δ r r, ∃ E : ideal e ≃+ (Fin r → ℤ),
      ∀ i x, E (rightMul e (basisElement D i) x) = Y i *ᵥ E x := by
    let _ := rightModule e
    refine cover _ (oppositeTrace D) expansion (oppositeTrace_cyclic D) Δ hd
      (regularCoefficients D) mult (regular_trace D) C (by unfold C tableBound; omega)
      ?_ r r le_rfl (ideal e) left
    intro s L _ _ hL
    obtain ⟨E⟩ := hL
    exact metric_branch (op ∘ basisElement D) expansion (regularCoefficients D) mult (estimate s) E
  obtain ⟨B,hB⟩ := ActionBlock.member he _ _ realization
  obtain ⟨n,F,hF⟩ := unpolarized_cover (block_mem k C Δ hr) (coordinates B he)
    (basisElement D) (basis_expansion D) hB ι mul unit inj onto
  refine ⟨n,F,Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le hs),
    Finset.mem_biUnion.mpr ⟨regularCoefficients D,mem,?_⟩⟩⟩
  unfold cornersOfTable
  rw [dite_eq_right nz]
  exact hF
end Q473Plus.Effect.RankTables
