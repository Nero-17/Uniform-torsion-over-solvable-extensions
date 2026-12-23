import s11_b2842_natural_regular
import s11_bx2809_1

noncomputable section
namespace Q473.FieldRegular2842
open BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting
open Natural2842 DifferentialExpansion2842

variable {k L K : Type} [Field k] [Field L] [Field K] [Algebra k L] [Algebra k K]
variable (e : L ≃ₐ[k] K) (n m : ℕ)

def transport : PluriForm k L n m →ₛₗ[e.toAlgHom.toRingHom] PluriForm k K n m :=
  Classical.choose (natural_regular e.toAlgHom n m ⊤ (fun _ => by simp)).1

theorem on_gen (v : Fin m → Fin n → L) :
    transport e n m (gen k L n m v) = gen k K n m (fun a i => e (v a i)) :=
  (Classical.choose_spec (natural_regular e.toAlgHom n m ⊤ (fun _ => by simp)).1).1 v

theorem back (x : PluriForm k L n m) :
    transport e.symm n m (transport e n m x) = x := by
  obtain ⟨b,hb⟩ := expansion k L n m x
  rw [← hb, Finsupp.sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro v _
  change transport e.symm n m (transport e n m (b v • gen k L n m v)) =
    b v • gen k L n m v
  rw [map_smulₛₗ, on_gen, map_smulₛₗ, on_gen]
  change e.symm (e (b v)) • gen k L n m (fun a i => e.symm (e (v a i))) = _
  simp only [AlgEquiv.symm_apply_apply]

theorem inverse_pair :
    Function.LeftInverse (transport e.symm n m) (transport e n m) ∧
    Function.RightInverse (transport e.symm n m) (transport e n m) :=
  ⟨back e n m, back e.symm n m⟩

theorem on_expansion (x : PluriForm k L n m) (t : ℕ) (c : Fin t → L)
    (z : Fin t → Fin m → Fin n → L)
    (hx : x = ∑ a, c a • gen k L n m (z a)) :
    transport e n m x =
      ∑ a, e (c a) • gen k K n m (fun j i => e (z a j i)) := by
  rw [hx, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smulₛₗ, on_gen] <;> rfl

theorem regular (x : PluriForm k L n m)
    (hx : ∀ P : ValuationSubring L, (∀ a : k, algebraMap k L a ∈ P) →
      IsRegularOn k n m (P : Set L) x)
    (O : ValuationSubring K) (hk : ∀ a : k, algebraMap k K a ∈ O) :
    IsRegularOn k n m (O : Set K) (transport e n m x) := by
  let P := O.comap e.toAlgHom.toRingHom
  have hp : ∀ a : k, algebraMap k L a ∈ P := by
    intro a
    change e (algebraMap k L a) ∈ O
    rw [e.commutes]
    exact hk a
  obtain ⟨t,c,z,hc,hz,he⟩ := hx P hp
  exact ⟨t, fun a => e (c a), fun a j i => e (z a j i),
    fun a => hc a, fun a j i => hz a j i, on_expansion e n m x t c z he⟩

theorem independent (g : Fin n → L) (hg : AlgebraicIndependent k g) :
    AlgebraicIndependent k (fun i => e (g i)) := by
  have h : MvPolynomial.aeval (R := k) (fun i => e (g i)) =
      e.toAlgHom.comp (MvPolynomial.aeval g) := by
    ext i
    simp
  rw [algebraicIndependent_iff_injective_aeval, h]
  exact e.injective.comp (algebraicIndependent_iff_injective_aeval.mp hg)

theorem field_regular (ω : Fin (n+1) → PluriForm k L n m)
    (g : Fin n → L) (h0 : ω 0 ≠ 0) (hg : AlgebraicIndependent k g)
    (hr : ∀ i : Fin n, ω i.succ = g i • ω 0)
    (hs : ∀ i (P : ValuationSubring L), (∀ a : k, algebraMap k L a ∈ P) →
      IsRegularOn k n m (P : Set L) (ω i)) :
    transport e n m (ω 0) ≠ 0 ∧
    AlgebraicIndependent k (fun i => e (g i)) ∧
    (∀ i : Fin n, transport e n m (ω i.succ) = e (g i) • transport e n m (ω 0)) ∧
    IndependentRatios k n m (fun i => transport e n m (ω i)) ∧
    ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) →
      IsRegularOn k n m (O : Set K) (transport e n m (ω i)) := by
  have hne : transport e n m (ω 0) ≠ 0 := fun h =>
    h0 ((inverse_pair e n m).1.injective (h.trans (map_zero _).symm))
  have hai := independent e n g hg
  have ratios (i : Fin n) :
      transport e n m (ω i.succ) = e (g i) • transport e n m (ω 0) := by
    rw [hr i, map_smulₛₗ] <;> rfl
  exact ⟨hne, hai, ratios, ⟨hne, fun i => e (g i), hai, ratios⟩,
    fun i => regular e n m (ω i) (hs i)⟩

#print axioms transport
#print axioms on_gen
#print axioms back
#print axioms inverse_pair
#print axioms on_expansion
#print axioms regular
#print axioms independent
#print axioms field_regular
end Q473.FieldRegular2842
