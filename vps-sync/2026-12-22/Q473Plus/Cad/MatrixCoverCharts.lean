import Q473Plus.Cad.CongruenceCharts
import Q473Plus.Cad.ConcreteTower
open MvPolynomial Set Filter Topology NormedSpace TopologicalSpace
namespace Q473Plus.Cad
open Q473Plus.Exact.Words Matrix

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C X : Type} [TopologicalSpace C] [NoetherianSpace C]


def MatrixCoverCharts {A : Type} [Group A] (p : ℕ) [Fact p.Prime] (I : Type) [DecidableEq I] [Fintype I] (pt : X → C) (M : X → Subgroup A)
    (t : Set k)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) k)
    : Prop := ∀ Z : Closeds C, IsIrreducible (Z : Set C) →
      ∃ (U : Set C) (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Countable R)
        (G : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p])) (_ : CompactSpace G) (D : Subgroup G) (f : G →* A)
        (L : ↥(pt ⁻¹' ((Z : Set C) ∩ U)) → Subgroup G)
        (base : ↥(pt ⁻¹' ((Z : Set C) ∩ U)) → R →+* k),
        IsClosed (D : Set G) ∧ (∀ x, IsClosed (L x : Set G)) ∧
        (∀ x (g : G), ∃ y ∈ L x, y⁻¹ * g ∈ D) ∧
        (∀ x, ∃ a : A, M x.val = ((L x).map f).map (MulAut.conj a).toMonoidHom) ∧
        (∀ r : R, r ≠ 0 → ∃ V : Set C, IsOpen V ∧ ((Z : Set C) ∩ V).Nonempty ∧
          ∀ x, pt x ∈ (Z : Set C) ∩ V →
            ∃ h : pt x ∈ (Z : Set C) ∩ U, base ⟨x,h⟩ r ≠ 0) ∧
    (∃ (P : Type) (_ : Field P) (_ : Algebra k P) (σ : D →* (P ≃ₐ[k] P)),
       (∀ H : Subgroup D, IsClosed (H : Set D) → H.index = 0 →
         Volume.GeometricTower p (fun j => (H.map ((reduceAt G j).comp D.subtype)).comap ((reduceAt G j).comp D.subtype)) (fun j vol =>
           ∃ W : IntermediateField k P, W.FG ∧ W ≠ ⊥ ∧
             Volume.PluricanonicalGrowth k W vol ∧
             (∀ g ∈ H, ∀ x ∈ W, σ g x = x) ∧
             (∀ g ∈ ((reduceAt G j).comp D.subtype).ker, ∀ x ∈ W, σ g x = x))) ∧
       ∀ J : Subgroup G, IsOpen (J : Set G) →
         (∀ g : G, ∃ y ∈ J, y⁻¹ * g ∈ D) →
         ∃ (n : ℕ) (S : Type) (_ : CommRing S) (_ : IsDomain S)
           (_ : Algebra R S) (_ : Module.Finite R S)
           (ξ : Fin n → P) (q : MvPolynomial (Fin n) k →+* S),
           (∀ z : P, (∀ g ∈ J.comap D.subtype, σ g z = z) →
             z ∈ IntermediateField.adjoin k (Set.range ξ)) ∧
           Function.Surjective q ∧ RingHom.ker q = RingHom.ker (aeval (R := k) ξ) ∧
    (∀ x, ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B)
      (_ : MulAction G (B →ₐ[K] k)) (y : B →ₐ[K] k) (σ : (k ≃ₐ[K] k) →* G)
      (v : S →+* k) (c : Fin n → B),
      σ.range ≤ L x ∧ (∀ g : G, g ∈ J ↔ g • y = y) ∧
      (∀ ω : k ≃ₐ[K] k, ∀ b, ω (y b) = (σ ω • y) b) ∧
      (∀ r, v (algebraMap R S r) = base x r) ∧
      (∀ i, v (q (MvPolynomial.X i)) = y (c i)) ∧ (∀ a, v (q (MvPolynomial.C a)) = a)))

theorem MatrixCoverCharts.toCongruence {A : Type} [Group A] {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {pt : X → C} {M : X → Subgroup A}
    {t : Set k} {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    (charts : MatrixCoverCharts p I pt M t K) :
    CongruenceCharts p I pt M t K := by
  intro Z hz
  obtain ⟨U,R,ring,dom,cnt,G,compact,D,f,L,base,hd,hc,hs,tr,op,P,fp,kp,σ,models,cover⟩ :=
    charts Z hz
  let e := Fintype.equivFin I
  let r := Matrix.reindexRingEquiv ℤ_[p] e
  let w := (weightOperator p (Fintype.card I)).comp r.toRingHom
  have cr : Continuous r := by
    apply continuous_matrix
    intro i j
    exact continuous_id.matrix_elem (e.symm i) (e.symm j)
  have cw : Continuous w := (weightOperator_continuous p _).comp cr
  have wi : Function.Injective w := (weightOperator_injective p _).comp r.injective
  let ρ := (Units.map w.toMonoidHom).comp G.subtype
  have c : Continuous (fun x : G => (ρ x).val) :=
    cw.comp (Units.continuous_val.comp continuous_subtype_val)
  have inj : Function.Injective (fun x : G => (ρ x).val) :=
    fun _ _ h => Subtype.ext (Units.ext (wi h))
  have hp := (Fact.out : p.Prime).pos
  let π := fun j => (reduceAt G j).comp D.subtype
  have hm : Antitone fun j => (π j).ker :=
    fun _ _ h _ hx => reduceAt_anti G h hx
  have pow : ∀ i, 0 < i → ∀ x ∈ (π i).ker, x ^ p ∈ (π (i+1)).ker := by
    intro i hi x hx
    change (x ^ p).val ∈ (reduceAt G (i+1)).ker
    rw [Subgroup.coe_pow]
    exact reduceAt_power G i hi x.val hx
  refine ⟨U,R,ring,dom,cnt,G,compact,D,f,L,base,hd,hc,hs,tr,op,P,fp,kp,σ,
    _,inferInstance,inferInstance,inferInstance,inferInstance,ρ.comp D.subtype,
    fun j => Matrix.GeneralLinearGroup I (ZMod (p^j)),inferInstance,inferInstance,π,
    lt_of_lt_of_le (by positivity) (weight_radius p _),
    (c.isClosedEmbedding inj).isEmbedding.comp IsEmbedding.subtypeVal, hm,
    fun j y => (reduceAt_closed G j y).preimage continuous_subtype_val,
    fun x hx => Subtype.ext (reduceAt_sep G x.val hx),
    congruence_powers p π hm pow,models,cover⟩

end Q473Plus.Cad

