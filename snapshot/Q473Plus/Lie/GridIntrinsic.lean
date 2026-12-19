import Q473Plus.Lie.PowerSplit
import Q473Plus.Exact.ClosedStep
import Q473Plus.Lie.GridSubgroup
import Q473Plus.Lie.GridPower
import Q473Plus.Lie.GridInverse
import Q473Plus.Lie.PullSeries
open scoped commutatorElement
namespace Q473Plus.Lie.Grid.Model
open Greenberg Matrix NormedSpace
noncomputable def gridBracket {p m : ℕ} [Fact p.Prime]
    (L : Submodule ℤ_[p] (Mat m p))
    (B : Mat m p →ₗ[ℤ_[p]] Mat m p →ₗ[ℤ_[p]] Mat m p)
    (power : ∀ x ∈ L, ∀ y ∈ L, B x y ∈ scaled (p : ℤ_[p]) 12 L) :
    L →ₗ[ℤ_[p]] L →ₗ[ℤ_[p]] L := by
  have mem (x y : L) : B x.val y.val ∈ L := by
    obtain ⟨a,ha,e⟩ := power _ x.property _ y.property
    exact e ▸ L.smul_mem ((p : ℤ_[p])^12) ha
  exact {
    toFun := fun x => ((B x.val).comp L.subtype).codRestrict L (mem x)
    map_add' := by intros; ext1; apply Subtype.ext; simp; rfl
    map_smul' := by intros; ext1; apply Subtype.ext; simp; rfl }

theorem grid_primary_intrinsic {p genus d₀ : ℕ} [Fact p.Prime] {T H : Type}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    [FiniteDimensional ℚ_[p] T] [Algebra ℚ T]
    [Group H]
    (theory : ∀ r, Decomposition r) (mb : SectionTheorem)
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
    {I J : Type}
    (X : U → Mat (2*genus) p) (contX : Continuous X)
    (deep : ∀ g, ∃ a, X g = (p : ℤ_[p])^2 • a)
    (expX : ∀ g, exp (ι (X g)) = ι g.val.val)
    (level : ∀ g : U, ∃ a, g.val.val - 1 = (p : ℤ_[p])^2 • a)
    (B : Mat (2*genus) p →ₗ[ℤ_[p]] Mat (2*genus) p →ₗ[ℤ_[p]] Mat (2*genus) p)
    (br : ∀ x y, B x y = x*y-y*x)
    (prod : let L := logGrid U X
            ∀ (power : ∀ a ∈ L, ∀ b ∈ L, B a b ∈ scaled (p : ℤ_[p]) 12 L)
              (x y : U) (hx : X x ∈ L) (hy : X y ∈ L),
            let a : L := ⟨X x,hx⟩
            let b : L := ⟨X y,hy⟩
            ∃ z : L, z.val = X (x*y) ∧ ∃ (t : L) (f : I → L),
              (2 : ℤ_[p]) • t = gridBracket L B power a b ∧
              HasSum f (z - (a+b) - t) ∧
              ∀ i, Q473Plus.Exact.higherWord (gridBracket L B power) p (Submodule.span ℤ_[p] {a,b}) 0 (f i))
    (words : let L := logGrid U X
             ∀ (power : ∀ a ∈ L, ∀ b ∈ L, B a b ∈ scaled (p : ℤ_[p]) 12 L)
               (x y : U) (hx : X x ∈ L) (hy : X y ∈ L),
             let a : L := ⟨X x,hx⟩
             let b : L := ⟨X y,hy⟩
             ∃ z : L, z.val = X ⁅x,y⁆ ∧ ∃ f : J → L,
               HasSum f (z - gridBracket L B power a b) ∧
               ∀ i, Q473Plus.Exact.higherWord (gridBracket L B power) p (Submodule.span ℤ_[p] {a,b}) 0 (f i))
    (fixed : ∀ g ∈ Subgroup.derivedSeries U h,
      ∀ j, (p : ℤ_[p])^k ∣ ((g.val.val *ᵥ v - v) j)) :
    k ≤ primaryExponent theory mb C D₀ genus d₀ h p := by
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
  have powX := fun g => logGrid_power U X ι inj small deep expX g (2*(2*genus)^2+12)
  let G : Subgroup U := {
    carrier := {g | X g ∈ L}
    one_mem' := show X 1 ∈ L by rw [one]; exact L.zero_mem
    inv_mem' := fun {g} hg => show X g⁻¹ ∈ L by rw [inv]; exact L.neg_mem hg
    mul_mem' := by
      intro x y hx hy
      obtain ⟨z,hz,_⟩ := prod power x y hx hy
      change X (x*y) ∈ L
      exact hz ▸ z.property }
  have inside : ∀ g ∈ G, X g ∈ L := fun _ hg => hg
  have hpow (g : U) : g^(p^(2*(2*genus)^2+12)) ∈ G := by
    change X (g^(p^(2*(2*genus)^2+12))) ∈ L
    rw [powX]
    exact ⟨X g,Submodule.subset_span ⟨g,rfl⟩,rfl⟩
  obtain ⟨logs,base,initial,lift,cong⟩ := logGrid_data U X ι deep expX G inside hpow powX level
  let lg : G → L := fun g => ⟨X g.val,inside _ g.property⟩
  let A := gridBracket L B power
  have pw (x y : L) : A x y ∈ scaled (p : ℤ_[p]) 12 ⊤ := by
    obtain ⟨a,ha,e⟩ := power _ x.property _ y.property
    exact ⟨⟨a,ha⟩,Submodule.mem_top,Subtype.ext e⟩
  let Dg : ℕ → Subgroup G := fun m => (Subgroup.derivedSeries G m).topologicalClosure
  have step (n : ℕ) : Dg (n+1) = (⁅Dg n,Dg n⁆ : Subgroup G).topologicalClosure := by
    exact Q473Plus.Exact.derived_closed_step G n
  have start : Dg 0 = ⊤ := by
    rw [show Dg 0 = (⊤ : Subgroup G).topologicalClosure from rfl]
    exact top_unique (Subgroup.le_topologicalClosure _)
  refine pair_primary_depth theory mb ι cont inj small C D₀ A L.subtype
    L.subtype_injective (fun x y => br x.val y.val) v prim π U D sub dev red logs
    E scalar compat S red' sand integers frame rowMap coord (U.subtype.comp G.subtype) Dg step
    lg ((contX.comp continuous_subtype_val).subtype_mk _) (Subtype.ext one)
    (fun g => Subtype.ext (inv g.val)) (by rw [start]; exact base) pw
    (I := I) (J := J) ?_ ?_ (fun _ g _ => initial g) (fun g _ => lift g)
    (fun g _ => cong g) ?_
  · intro x y
    obtain ⟨z,hz,h⟩ := prod power _ _ (inside _ x.property) (inside _ y.property)
    have e : z = lg (x*y) := Subtype.ext hz
    rw [e] at h
    exact h
  · intro x y
    obtain ⟨z,hz,h⟩ := words power _ _ (inside _ x.property) (inside _ y.property)
    have e : z = lg ⁅x,y⁆ := Subtype.ext hz
    rw [e] at h
    exact h
  · intro g hg j
    have subcl : closure (Subgroup.derivedSeries G h : Set G) ⊆
        G.subtype ⁻¹' closure (Subgroup.derivedSeries U h : Set U) := by
      apply closure_minimal _ (isClosed_closure.preimage (show Continuous G.subtype from continuous_subtype_val))
      intro z hz
      exact subset_closure (Subgroup.map_derivedSeries_le_derivedSeries G.subtype h ⟨z,hz,rfl⟩)
    let V : U → ℤ_[p] := fun u => (u.val.val *ᵥ v - v) j
    have ct : Continuous V := by
      simp only [V,Pi.sub_apply,Matrix.mulVec,dotProduct]
      fun_prop
    let a := (p : ℤ_[p])^k
    have cls : IsClosed (Set.range (fun b : ℤ_[p] => a*b)) :=
      (isCompact_range (show Continuous (fun b : ℤ_[p] => a*b) by fun_prop)).isClosed
    have clo : closure (Subgroup.derivedSeries U h : Set U) ⊆
        V ⁻¹' Set.range (fun b : ℤ_[p] => a*b) := by
      apply closure_minimal _ (cls.preimage ct)
      intro z hz
      obtain ⟨b,hb⟩ := fixed z hz j
      exact ⟨b,hb.symm⟩
    obtain ⟨b,hb⟩ := clo (subcl hg)
    exact ⟨b,hb.symm⟩
end Q473Plus.Lie.Grid.Model
