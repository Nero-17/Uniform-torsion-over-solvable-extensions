import ExactJoinLie19GridIntrinsic
import Q473Plus.Lie.GridDisk
open scoped commutatorElement
namespace Q473Plus.Lie.Grid.Model
open Greenberg Matrix NormedSpace Q473Plus.Exact
set_option maxHeartbeats 1000000 in
theorem greenberg_grid_primary_disk {p genus d₀ : ℕ} [Fact p.Prime] {T H : Type}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    [FiniteDimensional ℚ_[p] T] [Algebra ℚ T]
    [Group H]
    (theory : ∀ r, Decomposition r)
    (ι : Mat (2*genus) p →+* T) (cont : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ b : Mat (2*genus) p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
        (expSeries ℚ_[p] T).radius)
    (C : ℕ → ℕ → ℕ) (D₀ : ℕ)
    (v : Fin (2*genus) → ℤ_[p]) (prim : ∃ i, ¬ (p : ℤ_[p]) ∣ v i)
    (π : (Mat (2*genus) p)ˣ →* H) (U D : Subgroup (Mat (2*genus) p)ˣ) (sub : U ≤ D)
    (dev : ∀ u : (Mat (2*genus) p)ˣ, (∃ z : Mat (2*genus) p, (u : Mat (2*genus) p)-1 = (p : ℤ_[p])^2 • z) → u ∈ D)
    (red : ∀ u g : (Mat (2*genus) p)ˣ, (∃ z : Mat (2*genus) p, (u : Mat (2*genus) p)-(g : Mat (2*genus) p) =
      (p : ℤ_[p])^(primaryDepth C D₀ genus d₀ p) • z) → π u = π g)
    (E : T →+* Module.End (AlgebraicClosure ℚ_[p]) (Fin (2*genus) → (AlgebraicClosure ℚ_[p])))
    (scalar : ∀ z : ℚ_[p], E (algebraMap ℚ_[p] T z) =
      algebraMap (AlgebraicClosure ℚ_[p]) (Module.End (AlgebraicClosure ℚ_[p]) (Fin (2*genus) → (AlgebraicClosure ℚ_[p]))) (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) z))
    (compat : ∀ X w, E (ι X) w = X.map ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp (algebraMap ℤ_[p] ℚ_[p])) *ᵥ w)
    (S : Set (Mat (2*genus) p))
    (red' : ∀ u v : (Mat (2*genus) p)ˣ, π u = π v → ∀ i k, (p : ℤ_[p])^(primaryDepth C D₀ genus d₀ p) ∣ u.val i k - v.val i k)
    (sand : ∀ r, 1 ≤ r → r ≤ (2*genus) → Nearby.Sandwich S U (p : ℤ_[p]) (primaryDepth C D₀ genus d₀ p)
      (Nat.log p (C (2*genus^2) (d₀*p^(2*(2*genus)^2)))) r)
    (integers : ∀ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
      FiniteDimensional ℚ_[p] L → Nonempty (LocalIntegers p L))
    (frame : ∀ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
      FiniteDimensional ℚ_[p] L → Module.finrank ℚ_[p] L ≤ (2*genus) →
      ∀ O : LocalIntegers p L, Nonempty (Nearby.SplitFrame O S (Nat.log p D₀)))
    {h k : ℕ} (rowMap : Fin (2*genus) → T →L[ℚ_[p]] ℚ_[p])
    (coord : ∀ j b, rowMap j (ι b) = ((b *ᵥ v) j : ℚ_[p]))
    [Module ℤ_[p] T] [IsScalarTower ℤ_[p] ℚ_[p] T] [Module.IsTorsionFree ℤ_[p] T]
    [ContinuousSMul ℤ_[p] T] [IsUltrametricDist T]
    (bound : ∀ b : Mat (2*genus) p, ‖ι ((p : ℤ_[p])^2 • b)‖ ≤ ((p : ℝ)⁻¹)^2)
    (ref : FreeLieReferences p)
    (X : U → Mat (2*genus) p) (contX : Continuous X)
    (deep : ∀ g, ∃ a, X g = (p : ℤ_[p])^2 • a)
    (expX : ∀ g, exp (ι (X g)) = ι g.val.val)
    (level : ∀ g : U, ∃ a, g.val.val - 1 = (p : ℤ_[p])^2 • a)
    (B : Mat (2*genus) p →ₗ[ℤ_[p]] Mat (2*genus) p →ₗ[ℤ_[p]] Mat (2*genus) p)
    (br : ∀ x y, B x y = x*y-y*x)
    (fixed : ∀ g ∈ Subgroup.derivedSeries U h,
      ∀ j, (p : ℤ_[p])^k ∣ ((g.val.val *ᵥ v - v) j)) :
    k ≤ greenbergPrimaryExponent theory C D₀ genus d₀ h p := by
  let L := logGrid U X
  have sm (g : U) : ι (X g) ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius := by
    obtain ⟨a,ha⟩ := deep g
    rw [ha]
    exact small _
  have rank : Module.finrank ℤ_[p] (Mat (2*genus) p) ≤ (2*genus)^2 := by
    simp [Mat,Module.finrank_matrix,sq]
  have power : ∀ a ∈ L, ∀ b ∈ L, B a b ∈ scaled (p : ℤ_[p]) 12 L :=
    Q473Plus.Exact.log_lattice_power ι cont inj _ rank
      ((Units.coeHom (Mat (2*genus) p)).comp U.subtype) X level sm expX B br
  obtain ⟨one,inv⟩ := logGrid_inverse U X ι inj small deep expX
  let j : L →ₗ[ℤ_[p]] T := {
    toFun := fun x => ι x.val
    map_add' := by intros; exact map_add ι _ _
    map_smul' := by
      intro c x
      change ι (c • x.val) = c • ι x.val
      have h : IsClosed {a : ℤ_[p] | ι (a • x.val) = a • ι x.val} :=
        isClosed_eq (cont.comp (continuous_id.smul continuous_const)) (continuous_id.smul continuous_const)
      refine closure_minimal ?_ h (PadicInt.denseRange_natCast c)
      rintro _ ⟨n,rfl⟩
      change ι ((n : ℤ_[p]) • x.val) = (n : ℤ_[p]) • ι x.val
      rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,map_nsmul] }
  have emb : Topology.IsEmbedding j := by
    let : CompactSpace L := isCompact_iff_compactSpace.mp (Submodule.isCompact_of_fg (IsNoetherian.noetherian L))
    have cj : Continuous j := cont.comp continuous_subtype_val
    exact (cj.isClosedEmbedding (fun _ _ e => Subtype.ext (inj e))).isEmbedding
  let A := gridBracket L B power
  have pow (x y : L) : A x y ∈ scaled (p : ℤ_[p]) 12 ⊤ := by
    obtain ⟨z,hz,eq⟩ := power _ x.property _ y.property
    exact ⟨⟨z,hz⟩,Submodule.mem_top,Subtype.ext eq⟩
  let R : T →ₗ[ℤ_[p]] T →ₗ[ℤ_[p]] T := LinearMap.mk₂ ℤ_[p] (fun x y : T => x*y-y*x)
    (by intros; rw [add_mul,mul_add]; abel)
    (by intro c x y; simp only [← IsScalarTower.algebraMap_smul ℚ_[p] c,smul_mul_assoc,mul_smul_comm,smul_sub])
    (by intros; rw [add_mul,mul_add]; abel)
    (by intro c x y; simp only [← IsScalarTower.algebraMap_smul ℚ_[p] c,smul_mul_assoc,mul_smul_comm,smul_sub])
  have rep (x y : L) : R (j x) (j y) = j (A x y) := by
    change ι x.val * ι y.val - ι y.val * ι x.val = ι (B x.val y.val)
    rw [br,map_sub,map_mul,map_mul]
  have div (x : L) : ∃ a, x.val = (p : ℤ_[p])^2 • a := by
    obtain ⟨z,_,e⟩ := x.property
    change (p : ℤ_[p])^(2*(2*genus)^2+12) • z = x.val at e
    rw [← e,show 2*(2*genus)^2+12 = 2+(2*(2*genus)^2+10) by omega,pow_add,mul_smul]
    exact ⟨_,rfl⟩
  have js (x : L) : j x ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius := by
    obtain ⟨a,ha⟩ := div x
    change ι x.val ∈ _
    rw [ha]
    exact small a
  have jb (x : L) : ‖j x‖ ≤ ((p : ℝ)⁻¹)^2 := by
    obtain ⟨a,ha⟩ := div x
    change ‖ι x.val‖ ≤ _
    rw [ha]
    exact bound a
  obtain ⟨I,J,series⟩ := intrinsic_disk A R (fun _ _ => rfl) j emb rep pow jb js ref
  have identify (z : L) (g : U) (he : exp (j z) = ι g.val.val) : z.val = X g := by
    apply inj
    have e := log_intertwine (js z) (sm g) (a := 1) (by rw [one_mul,mul_one,he,expX])
    simp only [one_mul,mul_one] at e; exact e
  refine greenberg_grid_primary_intrinsic (I := I) (J := J) theory ι cont inj small C D₀ v prim π U D sub dev red
    E scalar compat S red' sand integers frame rowMap coord X contX deep expX level B br ?_ ?_ fixed
  · intro _ _ x y hx hy a b
    obtain ⟨z,t,f,he,ht,hs,hf⟩ := (series a b).1
    refine ⟨z,identify z _ ?_,t,f,ht,hs,hf⟩
    rw [he]
    change exp (ι (X x)) * exp (ι (X y)) = _
    rw [expX,expX,← map_mul]
    rfl
  · intro _ _ x y hx hy a b
    obtain ⟨z,f,he,hs,hf⟩ := (series a b).2
    refine ⟨z,identify z _ ?_,f,hs,hf⟩
    rw [he]
    change exp (ι (X x)) * exp (ι (X y)) * exp (-ι (X x)) * exp (-ι (X y)) = _
    rw [← map_neg,← map_neg,← inv,← inv,expX,expX,expX,expX,← map_mul,← map_mul,← map_mul]
    rfl
end Q473Plus.Lie.Grid.Model

