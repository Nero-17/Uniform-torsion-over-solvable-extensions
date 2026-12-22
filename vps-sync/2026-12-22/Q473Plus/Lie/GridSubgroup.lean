import Q473Plus.Lie.LogGrid

namespace Q473Plus.Exact
open Q473Plus.Lie

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℤ_[p] V]
    [Module.IsTorsionFree ℤ_[p] V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [T2Space V] [ContinuousSMul ℤ_[p] V]

theorem gridProductWords {I : Type*}
    (b : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V) (L : Submodule ℤ_[p] V) (fg : L.FG)
    (jac : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z))
    (power : ∀ x ∈ L, ∀ y ∈ L, b x y ∈ scaled (p : ℤ_[p]) 12 L)
    (x y z t : V) (hx : x ∈ L) (hy : y ∈ L)
    (half : (2 : ℤ_[p]) • t = b x y) (f : I → V)
    (sum : HasSum f (z - t)) (words : ∀ i, higherWord b p L 0 (f i)) :
    z ∈ L := by
  have inject (k : ℕ) : Function.Injective fun v : V => (p : ℤ_[p])^k • v :=
    smul_right_injective V (pow_ne_zero _ (NeZero.ne _))
  have fg' : (layer b L 1).FG := by
    have h := Submodule.FG.map₂ b fg fg
    rw [Submodule.map₂_eq_span_image2] at h
    exact h
  have fg'' : (scaled (p : ℤ_[p]) 1 (layer b L 1)).FG := fg'.map _
  have err := wordSeries b p L jac power padicFactor inject 0 f _
    (Submodule.isCompact_of_fg fg'').isClosed sum words
  have sub : layer b L 1 ≤ L := by
    rw [layer]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v,hv,w,hw,rfl⟩
    obtain ⟨u,hu,eq⟩ := power v hv w hw
    exact eq ▸ L.smul_mem ((p : ℤ_[p])^12) hu
  have bx := power x hx y hy
  have ht : t ∈ scaled (p : ℤ_[p]) 0 L := by
    obtain ⟨u,hu⟩ := padicFactor (p := p) 2 (by decide)
    apply cancel_denominator (p : ℤ_[p]) _ u hu (inject _)
    have cost := (multiplicity_le_nat_log (p := p) 2).trans (Nat.log_le_self p 2)
    rw [Nat.cast_ofNat,half]
    exact scaled_anti _ _ (by omega) bx
  obtain ⟨v,hv,eq⟩ := ht
  obtain ⟨w,hw,eq'⟩ := err
  change (p : ℤ_[p])^0 • v = t at eq
  change (p : ℤ_[p])^(0+1) • w = z - t at eq'
  rw [pow_zero,one_smul] at eq
  have h : z - t ∈ L := eq' ▸ L.smul_mem _ (sub hw)
  exact (L.sub_mem_iff_left (eq ▸ hv)).mp h

end Q473Plus.Exact

namespace Q473Plus.Lie.Grid.Model
open Q473Plus.Exact
theorem logGrid_subgroup {p m : ℕ} [Fact p.Prime] {I : Type}
    (U : Subgroup (Mat m p)ˣ) (X : U → Mat m p)
    (B : Mat m p →ₗ[ℤ_[p]] Mat m p →ₗ[ℤ_[p]] Mat m p)
    (jac : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (power : ∀ x ∈ logGrid U X, ∀ y ∈ logGrid U X, B x y ∈ scaled (p : ℤ_[p]) 12 (logGrid U X))
    (one : X 1 = 0) (inv : ∀ g, X g⁻¹ = -X g)
    (powX : ∀ g : U, X (g^(p^(2*m^2+12))) = (p : ℤ_[p])^(2*m^2+12) • X g)
    (prod : ∀ x y, X x ∈ logGrid U X → X y ∈ logGrid U X →
      ∃ (t : Mat m p) (f : I → Mat m p), (2 : ℤ_[p]) • t = B (X x) (X y) ∧
        HasSum f (X (x*y) - (X x + X y) - t) ∧
          ∀ i, higherWord B p (Submodule.span ℤ_[p] {X x,X y}) 0 (f i)) :
    ∃ G : Subgroup U, (∀ g, g ∈ G ↔ X g ∈ logGrid U X) ∧
      ∀ g : U, g^(p^(2*m^2+12)) ∈ G := by
  let L := logGrid U X
  have mul : ∀ x y, X x ∈ L → X y ∈ L → X (x*y) ∈ L := by
    intro x y hx hy
    obtain ⟨t,f,half,hs,hw⟩ := prod x y hx hy
    have fg : L.FG := IsNoetherian.noetherian _
    exact (L.sub_mem_iff_left (L.add_mem hx hy)).mp
      (gridProductWords B L fg jac power _ _ _ t hx hy half f hs (fun i => pair_word hx hy (hw i)))
  let G : Subgroup U := {
    carrier := {g | X g ∈ L}
    one_mem' := show X 1 ∈ L by rw [one]; exact L.zero_mem
    inv_mem' := fun {g} hg => show X g⁻¹ ∈ L by rw [inv]; exact L.neg_mem hg
    mul_mem' := fun {x y} => mul x y }
  refine ⟨G,fun _ => Iff.rfl,?_⟩
  intro g
  change X (g^(p^(2*m^2+12))) ∈ logGrid U X
  rw [powX]
  exact ⟨X g,Submodule.subset_span ⟨g,rfl⟩,rfl⟩
end Q473Plus.Lie.Grid.Model
