import Q473Plus.CoreStability
namespace Q473Plus
open Filter Q473.Main Q473.Variety Q473.Fields Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height Exact Q473.PrimeBridge
variable {g d : ℕ}

def CommonLaw (analytic : GeometricUniformisation) (i : Member g d) : Prop :=
  ∃ q N : ℕ, 0 < q ∧ ∀ (p : ℕ) [Fact p.Prime],
    ∃ (a : ℕ → Fin (2*i.variety.dim) → ℕ) (r : Fin (2*i.variety.dim) → ℚ),
      (∀ h, Monotone (a h)) ∧ (∀ j, 0 ≤ r j) ∧
      Fintype.card {j // 0 < r j} = Module.finrank ℚ_[p] (coreSpace (actualImage analytic p i)) ∧
      ∀ h ≥ N, Nonempty (PrimaryTower i.variety p h ≃+ (∀ j, ZMod (p ^ a h j))) ∧
        ∀ j, (a (h+q) j : ℚ) - a h j = (2^q-1)*r j*2^h

theorem common_law (analytic : GeometricUniformisation) (i : Member g d)
    [∀ h, Finite (torsionOver i.variety (solvableLayer i.K h))]
    (faltings : TateSemisimplicity) (refs : ∀ p : ℕ, ∀ [Fact p.Prime], FreeLieReferences p)
    (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (support : ∀ p : ℕ, p.Prime → p ∉ S → ∀ x : SolTorsion i.variety, p • x = 0 → x = 0) :
    CommonLaw analytic i := by
  classical
  let : ∀ p : ↥S, Fact p.val.Prime := fun p => ⟨hp p p.property⟩
  let : ∀ (p h : ℕ), Finite (PrimaryTower i.variety p h) :=
    fun p h => primaryFinite i.variety p h
  have law (p : ↥S) := actual_core_spectrum (p := p.val) analytic i faltings (refs p.val)
  unfold RankedSpectrum at law
  choose a r b q hq per mono pos card tailLaw using law
  choose N good using fun p => eventually_atTop.1 (tailLaw p)
  let Q := ∏ p : ↥S, q p
  refine ⟨Q,Finset.univ.sup N,Finset.prod_pos (fun p _ => hq p),?_⟩
  intro p inst
  by_cases hm : p ∈ S
  · let t : ↥S := ⟨p,hm⟩
    refine ⟨a t,r t,mono t,pos t,card t,?_⟩
    intro h hh
    have hn : N t ≤ h := (Finset.le_sup (f := N) (Finset.mem_univ t)).trans hh
    refine ⟨(good t h hn).1,?_⟩
    intro j
    have eq : b t j (h+Q) = b t j h := by
      obtain ⟨k,hk⟩ := (Finset.dvd_prod_of_mem q (Finset.mem_univ t) : q t ∣ Q)
      rw [show Q = q t * k from hk]
      clear hk
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,per t j,ih]
    rw [(good t (h+Q) (by omega)).2 j,(good t h hn).2 j,eq,pow_add]
    ring
  · have killpow (k : ℕ) (x : SolTorsion i.variety) (hx : (p^k) • x = 0) : x = 0 := by
      induction k with
      | zero => simpa using hx
      | succ k ih =>
        rw [pow_succ',mul_smul] at hx
        exact ih (support p inst.out hm _ hx)
    let : Subsingleton (primaryPart (SolTorsion i.variety) p) := by
      apply subsingleton_of_forall_eq 0
      intro x
      obtain ⟨k,hk⟩ := x.property
      exact Subtype.ext (killpow k _ hk)
    have hz := (primary_core analytic i p faltings (refs p)).mp inferInstance
    refine ⟨fun _ _ => 0,fun _ => 0,fun _ _ _ _ => le_rfl,fun _ => le_rfl,?_,?_⟩
    · rw [hz]; simp
    intro h _
    have : Subsingleton (PrimaryTower i.variety p h) := by
      apply subsingleton_of_forall_eq 0
      intro x
      obtain ⟨k,hk⟩ := x.val.property
      exact Subtype.ext (Subtype.ext (killpow k _ hk))
    let : Subsingleton (ZMod (p ^ (0 : ℕ))) := by rw [pow_zero]; infer_instance
    refine ⟨?_,fun j => by simp⟩
    exact ⟨{ toFun := fun _ => 0, invFun := fun _ => 0,
             left_inv := fun _ => Subsingleton.elim _ _,
             right_inv := fun _ => Subsingleton.elim _ _,
             map_add' := fun _ _ => Subsingleton.elim _ _ }⟩
theorem actual_common_law (hg : 0 < g) (hd : 0 < d)
    (jacobian : FixedRelativeJacobian) (serre : SerreHyperplaneHilbert)
    (goel : GoelTheorem) (analytic : GeometricUniformisation)
    (semisimple : GroundSemisimplicity) (lattices : OrderLatticeFiniteness)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (faltings : TateSemisimplicity) (refs : ∀ p : ℕ, ∀ [Fact p.Prime], FreeLieReferences p)
    (i : Member g d) :
    CommonLaw analytic i := by
  obtain ⟨a,b⟩ := solvable_torsion_of_jacobian hg hd jacobian serre goel analytic
    semisimple lattices poincare quotients
  have ps := geometric_of_field_prime a
  have cards := fun h => geometric_of_field_card (b h)
  let : ∀ h, Finite (torsionOver i.variety (solvableLayer i.K h)) := by
    intro h
    obtain ⟨_,bound⟩ := cards h
    exact (bound i.K i.variety i.dimension i.degree i.nonCM).1
  obtain ⟨S,hp,hs⟩ := ps
  have supp : ∀ p : ℕ, p.Prime → p ∉ S → ∀ x : SolTorsion i.variety, p • x = 0 → x = 0 := by
    intro p h hm x hx
    exact Subtype.ext (hs i.K i.variety i.dimension i.degree i.nonCM p h hm x.val
      x.property (congrArg Subtype.val hx))
  exact common_law analytic i faltings refs S hp supp
end Q473Plus
