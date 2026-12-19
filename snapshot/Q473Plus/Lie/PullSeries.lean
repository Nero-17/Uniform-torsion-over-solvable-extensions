import Q473Plus.Lie.PullWord
namespace Q473Plus.Lie
open Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {V T : Type}
  [AddCommGroup V] [Module ℤ_[p] V] [AddCommGroup T] [Module ℤ_[p] T]
  [Module.IsTorsionFree ℤ_[p] T]
  (A : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V) (B : T →ₗ[ℤ_[p]] T →ₗ[ℤ_[p]] T)
  (ι : V →ₗ[ℤ_[p]] T) (inj : Function.Injective ι)
  (rep : ∀ x y, B (ι x) (ι y) = ι (A x y))
  (jac : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
  (power : ∀ x y, A x y ∈ scaled (p : ℤ_[p]) 12 ⊤)
variable [TopologicalSpace V] [TopologicalSpace T]
include inj rep jac power in
theorem pull_series {I : Type} (emb : Topology.IsEmbedding ι)
    (x y z : V) (f : I → T) (sum : HasSum f (ι z))
    (terms : ∀ i, higherWord B p (Submodule.span ℤ_[p] {ι x,ι y}) 0 (f i)) :
    ∃ g : I → V, HasSum g z ∧ ∀ i, higherWord A p (Submodule.span ℤ_[p] {x,y}) 0 (g i) := by
  choose g eq hw using fun i => pull_word A B ι inj rep jac power x y (f i) (terms i)
  refine ⟨g,?_,hw⟩
  apply emb.tendsto_nhds_iff.mpr
  simp only [Function.comp_def,map_sum,eq]
  exact sum

include inj rep power in
omit [TopologicalSpace V] [TopologicalSpace T] in
theorem pull_half (x y : V) (t : T) (ht : (2 : ℤ_[p]) • t = B (ι x) (ι y)) :
    ∃ u : V, ι u = t ∧ (2 : ℤ_[p]) • u = A x y := by
  have mem : t ∈ scaled (p : ℤ_[p]) 0 (LinearMap.range ι) := by
    obtain ⟨a,ha⟩ := padicFactor (p := p) 2 (by decide)
    apply cancel_denominator (p : ℤ_[p]) _ a ha
      (smul_right_injective T (pow_ne_zero _ (NeZero.ne _)))
    have cost := (multiplicity_le_nat_log (p := p) 2).trans (Nat.log_le_self p 2)
    rw [Nat.cast_ofNat,ht,rep]
    apply scaled_anti _ _ (show multiplicity p 2 + 0 ≤ 12 by omega)
    obtain ⟨c,_,hc⟩ := power x y
    change (p : ℤ_[p])^12 • c = A x y at hc
    refine ⟨ι c,⟨c,rfl⟩,?_⟩
    change (p : ℤ_[p])^12 • ι c = ι (A x y)
    rw [← hc,map_smul]
  obtain ⟨_,⟨u,rfl⟩,e⟩ := mem
  change (p : ℤ_[p])^0 • ι u = t at e
  rw [pow_zero,one_smul] at e
  exact ⟨u,e,inj (by rw [map_smul,e,ht,rep])⟩
include inj rep jac power in
theorem pull_product {I : Type} (emb : Topology.IsEmbedding ι)
    (x y z : V) (t : T) (f : I → T) (ht : (2 : ℤ_[p]) • t = B (ι x) (ι y))
    (sum : HasSum f (ι z - (ι x + ι y) - t))
    (terms : ∀ i, higherWord B p (Submodule.span ℤ_[p] {ι x,ι y}) 0 (f i)) :
    ∃ (u : V) (g : I → V), (2 : ℤ_[p]) • u = A x y ∧ HasSum g (z - (x+y) - u) ∧
      ∀ i, higherWord A p (Submodule.span ℤ_[p] {x,y}) 0 (g i) := by
  obtain ⟨u,rfl,hu⟩ := pull_half A B ι inj rep power x y t ht
  rw [← map_add,← map_sub,← map_sub] at sum
  obtain ⟨g,hg,hw⟩ := pull_series A B ι inj rep jac power emb x y _ f sum terms
  exact ⟨u,g,hu,hg,hw⟩

include inj rep jac power in
theorem pull_commutator {J : Type} (emb : Topology.IsEmbedding ι)
    (x y z : V) (f : J → T) (sum : HasSum f (ι z - B (ι x) (ι y)))
    (terms : ∀ i, higherWord B p (Submodule.span ℤ_[p] {ι x,ι y}) 0 (f i)) :
    ∃ g : J → V, HasSum g (z - A x y) ∧
      ∀ i, higherWord A p (Submodule.span ℤ_[p] {x,y}) 0 (g i) := by
  rw [rep,← map_sub] at sum
  exact pull_series A B ι inj rep jac power emb x y _ f sum terms
end Q473Plus.Lie
