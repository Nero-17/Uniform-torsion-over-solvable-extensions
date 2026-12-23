import s11_b2842_natural_regular
import s11_2832_geo_tuple

noncomputable section
namespace Q473.RegularIffClean2842
open BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting
open Natural2842

section
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]
noncomputable def wedgeD (n : ℕ) (z : Fin n → K) : ⋀[K]^n (Ω[K⁄k]) :=
  exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (z i)
def IsRegularOn (n m : ℕ) (S : Set K) (ω : PluriForm k K n m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ S) ∧
    (∀ a e i, z a e i ∈ S) ∧
      ω = ∑ a, c a • (PiTensorProduct.tprod K fun e => wedgeD k n (z a e) : PluriForm k K n m)
end
#print axioms wedgeD
#print axioms IsRegularOn

variable {k L K : Type} [Field k] [Field L] [Field K] [Algebra k L] [Algebra k K]
  (e : L ≃ₐ[k] K) (n m : ℕ)

def forward : PluriForm k L n m →ₛₗ[e.toAlgHom.toRingHom] PluriForm k K n m :=
  (natural_regular e.toAlgHom n m ⊤ (fun _ => ValuationSubring.mem_top _)).1.choose
#print axioms forward

theorem basic_formula (z : Fin m → Fin n → L) :
    forward e n m (gen k L n m z) = gen k K n m (fun j i => e (z j i)) :=
  (natural_regular e.toAlgHom n m ⊤ (fun _ => ValuationSubring.mem_top _)).1.choose_spec.1 z
#print axioms basic_formula

theorem scalar_formula (a : L) (x : PluriForm k L n m) :
    forward e n m (a • x) = e a • forward e n m x :=
  map_smulₛₗ (forward e n m) a x
#print axioms scalar_formula

theorem backwards_forward (x : PluriForm k L n m) :
    forward e.symm n m (forward e n m x) = x := by
  classical
  obtain ⟨b, hb⟩ := DifferentialExpansion2842.expansion k L n m x
  rw [← hb, Finsupp.sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro z _
  change forward e.symm n m (forward e n m (b z • gen k L n m z)) =
    b z • gen k L n m z
  rw [scalar_formula, basic_formula, scalar_formula, basic_formula]
  simp only [AlgEquiv.symm_apply_apply]
#print axioms backwards_forward

theorem forward_backwards (x : PluriForm k K n m) :
    forward e n m (forward e.symm n m x) = x :=
  backwards_forward e.symm n m x
#print axioms forward_backwards

theorem move_expansion (S : Set L) (T : Set K) (h : ∀ a ∈ S, e a ∈ T)
    (x : PluriForm k L n m) (hx : IsRegularOn k n m S x) :
    IsRegularOn k n m T (forward e n m x) := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hx
  refine ⟨t, fun a => e (c a), fun a j i => e (z a j i),
    fun a => h _ (hc a), fun a j i => h _ (hz a j i), ?_⟩
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  change forward e n m (c a • gen k L n m (z a)) =
    e (c a) • gen k K n m (fun j i => e (z a j i))
  rw [scalar_formula, basic_formula]
#print axioms move_expansion

theorem regular_iff (O : ValuationSubring K) (x : PluriForm k L n m) :
    IsRegularOn k n m (O.comap e.toAlgHom.toRingHom : Set L) x ↔
      IsRegularOn k n m (O : Set K) (forward e n m x) := by
  constructor
  · exact move_expansion e n m _ _ (fun _ ha => ha) x
  · intro hx
    have h : ∀ a ∈ (O : Set K), e.symm a ∈ (O.comap e.toAlgHom.toRingHom : Set L) := by
      intro a ha
      change e (e.symm a) ∈ O
      rwa [AlgEquiv.apply_symm_apply]
    have hr := move_expansion e.symm n m _ _ h _ hx
    rwa [backwards_forward] at hr
#print axioms regular_iff

theorem base_iff (O : ValuationSubring K) :
    (∀ a : k, algebraMap k L a ∈ O.comap e.toAlgHom.toRingHom) ↔
      (∀ a : k, algebraMap k K a ∈ O) := by
  change (∀ a : k, e (algebraMap k L a) ∈ O) ↔ _
  simp only [AlgEquiv.commutes]
#print axioms base_iff

theorem all_tests (x : PluriForm k L n m)
    (hx : ∀ P : ValuationSubring L, (∀ a : k, algebraMap k L a ∈ P) →
      IsRegularOn k n m (P : Set L) x) :
    ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
      IsRegularOn k n m (O : Set K) (forward e n m x) := by
  intro O hO
  exact (regular_iff e n m O x).mp (hx _ ((base_iff e O).mpr hO))
#print axioms all_tests

theorem all_tests_iff (x : PluriForm k L n m) :
    (∀ P : ValuationSubring L, (∀ a : k, algebraMap k L a ∈ P) →
      IsRegularOn k n m (P : Set L) x) ↔
    (∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
      IsRegularOn k n m (O : Set K) (forward e n m x)) := by
  refine ⟨all_tests e n m x, fun h => ?_⟩
  have h' := all_tests e.symm n m _ h
  rw [backwards_forward] at h'
  exact h'
#print axioms all_tests_iff

theorem ratios (ω : Fin (n + 1) → PluriForm k L n m) (g : Fin n → L)
    (h0 : ω 0 ≠ 0) (hg : AlgebraicIndependent k g)
    (hr : ∀ i : Fin n, ω i.succ = g i • ω 0) :
    forward e n m (ω 0) ≠ 0 ∧
    AlgebraicIndependent k (fun i => e (g i)) ∧
    (∀ i : Fin n, forward e n m (ω i.succ) = e (g i) • forward e n m (ω 0)) ∧
    IndependentRatios k n m (fun i => forward e n m (ω i)) := by
  have hn : forward e n m (ω 0) ≠ 0 := by
    intro h
    apply h0
    rw [← backwards_forward e n m (ω 0), h, map_zero]
  have ha : AlgebraicIndependent k (fun i => e (g i)) :=
    hg.map' (f := e.toAlgHom) e.injective
  have hm : ∀ i : Fin n, forward e n m (ω i.succ) = e (g i) • forward e n m (ω 0) := by
    intro i
    rw [hr i, scalar_formula]
  exact ⟨hn, ha, hm, hn, fun i => e (g i), ha, hm⟩
#print axioms ratios

theorem family (ω : Fin (n + 1) → PluriForm k L n m)
    (hω : IndependentRatios k n m ω)
    (hreg : ∀ i, ∀ P : ValuationSubring L, (∀ a : k, algebraMap k L a ∈ P) →
      IsRegularOn k n m (P : Set L) (ω i)) :
    IndependentRatios k n m (fun i => forward e n m (ω i)) ∧
    ∀ i, ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
      IsRegularOn k n m (O : Set K) (forward e n m (ω i)) := by
  obtain ⟨h0, g, hg, hr⟩ := hω
  exact ⟨(ratios e n m ω g h0 hg hr).2.2.2, fun i => all_tests e n m _ (hreg i)⟩
#print axioms family

end Q473.RegularIffClean2842
