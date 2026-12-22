import Q473Plus.Effect.MarkedRigidity
import Q473Plus.CongruenceRigidity
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open Q473Plus.Exact Q473Plus.Exact.Words
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank


open Q473.Polar Coleman Matrix

open UniformBombieriLang.UniformPoints.PointBounds

theorem rigidity_below {g d B : ℕ} {bounds : ℕ → ℕ}
    (orders : ∀ i : Member g d,
      (∀ x : i.variety.fieldPoints (solvableClosure i.K), 0 < addOrderOf x →
        ∀ p : ℕ, p.Prime → p ∣ addOrderOf x → p ≤ B) ∧
      ∀ h, Finite ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ∧
        Nat.card ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ≤ bounds h)
    (images : ∀ p : ℕ, ∀ [Fact p.Prime], p ≤ B → IntegralTypes g d p) :
    FilteredFiniteness g d := by
  classical
  let S := (Finset.range (B+1)).filter Nat.Prime
  have hp (p : ℕ) (h : p ∈ S) := (Finset.mem_filter.mp h).2
  have cards := (claims_of_orders orders).2
  have localFinite : ∀ p : ℕ, p ∈ S → ∃ c : ℕ, ∃ f : Member g d → Fin c,
      ∀ i j, f i = f j → Nonempty (FilteredEquiv
        (primaryLayers id (layers i.variety) p)
        (primaryLayers id (layers j.variety) p)) := by
    intro p hm
    let _ : Fact p.Prime := ⟨hp p hm⟩
    obtain ⟨N,hN,dN,coord,c,f,same⟩ := images p (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hm).1))
    refine ⟨c,f,fun i j h => ?_⟩
    obtain ⟨a,e,he⟩ := same i j h
    have fin : ∀ (z : Member g d) h, Finite (torsionOver z.variety (solvableLayer z.K h)) := by
      intro z n
      obtain ⟨_,bound⟩ := cards n
      exact (bound z.K z.variety z.dimension z.degree z.nonCM).1
    have := fin i
    have := fin j
    apply localFromDivision i.variety j.variety p
    intro n hn
    exact ⟨((divisionToMatrix i.variety (coord i) n hn).trans
      (conjugateFiltration a e he n)).trans
        (divisionToMatrix j.variety (coord j) n hn).symm⟩
  
  choose c f matchLocal using fun p : ↥S => localFinite p p.property
  let val : ↥S → ℕ := Subtype.val
  refine finiteFilteredRepresentatives (fun i : Member g d => layers i.variety)
    (fun i => primaryLayers val (layers i.variety)) ?_
    (D := fun p => Fin (c p)) (fun i p => f p i) (fun i j p => matchLocal p i j)
  intro i
  refine ⟨decompose val (fun p => hp p p.property) Subtype.val_injective ?_ ?_
    (layers i.variety)⟩
  · intro x
    obtain ⟨n, hn, he⟩ := x.property.2
    exact Nat.pos_of_dvd_of_pos (addOrderOf_dvd_of_nsmul_eq_zero
      (show n • x = 0 from Subtype.ext he)) hn
  · rintro p hprime ⟨y, hy, hne⟩
    have hmem : p ∈ S := by
      let _ : Fact p.Prime := ⟨hprime⟩
      let e := i.variety.fieldTorsionEquiv (solvableClosure i.K)
      obtain ⟨z,hz⟩ := e.surjective y
      have hz0 : p • z = 0 := by
        apply e.injective
        rw [map_nsmul,hz,hy,map_zero]
      have nz : z.val ≠ 0 := by
        intro he
        have z0 : z = 0 := Subtype.ext he
        exact hne (hz.symm.trans ((congrArg e z0).trans (map_zero e)))
      have eq := addOrderOf_eq_prime (show p • z.val = 0 from congrArg Subtype.val hz0) nz
      have le := (orders i).1 z.val (eq.symm ▸ hprime.pos) p hprime (dvd_of_eq eq.symm)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le le),hprime⟩
    exact ⟨⟨p,hmem⟩,rfl⟩

theorem finite_congruence_rigidity {g d : ℕ} (levi : LeviReference) (white : WhiteheadReference) (mb : SectionTheorem)
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)

    (count : ℕ → ℕ → ℕ)
    (positive : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
        markedHomology W.variety (count W.variety.dim b))
    (cube : CubeMinimaReference)
    (ref : ∀ p : ℕ, [Fact p.Prime] → FreeLieReferences p)
    (lang : Uniform) :
  let rank := fourthRank (fun m _ => 4*m^2)
  let tables := fourthTables (metricTables count)
  let families := fun a b => cornerCatalog (rank a b) (tables a b)
  let ranks := fun a b => (families a b).sup Sigma.fst
  let slices := fun a b => tableSlice (families a b)
  let D := catalogDisc (ranks g (d * 3 ^ ((2*g)^4))) (2*g) (slices g (d * 3 ^ ((2*g)^4)))
  let C := catalogDegree (fun a b => ranks (2*a) b) (fun a b => slices (2*a) b)
  (∀ q : ℕ, ∀ [Fact q.Prime], q ≤ Q473Plus.Lie.primeCutoff C D g d →
    CongruenceFamily g d q analytic) → FilteredFiniteness g d := by
  intro rank tables families ranks slices D C charts
  let theory := decomposition_of_references levi white
  apply rigidity_below (B := Q473Plus.Lie.primeCutoff C D g d)
    (bounds := layerBound theory mb C D g d)
  · intro i
    have out := cube_torsion levi white mb analytic ss poincare quotients count positive cube ref i
    exact ⟨out.1,fun h => ⟨(out.2 h).1,(out.2 h).2.1⟩⟩
  · exact fun q _ hq => (charts q hq).integral lang

end Q473Plus.Effect.RankTables
