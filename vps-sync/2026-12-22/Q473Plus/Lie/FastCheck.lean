import Q473Plus.Lie.GridMatrix
open scoped commutatorElement
namespace Q473Plus.Lie.Grid.Model
open Greenberg Matrix NormedSpace Q473Plus.Exact Q473Plus.Exact.Words
set_option maxHeartbeats 1800000
theorem fastcheck_pair_primary_depth {p m : ℕ} [Fact p.Prime] {T M H : Type}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    [FiniteDimensional ℚ_[p] T] [Algebra ℚ T]
    [AddCommGroup M] [Module ℤ_[p] M] [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M]
    [Group H]
    (theory : ∀ r, Decomposition r) (mb : SectionTheorem)
    (ι : Mat m p →+* T) (cont : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ b : Mat m p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
        (expSeries ℚ_[p] T).radius)
    {n : ℕ} (hn : 2 ≤ n)
    (A : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] M) (ρ : M →ₗ[ℤ_[p]] Mat m p)
    (faithful : Function.Injective ρ) (rep : ∀ x y, ρ (A x y) = ρ x * ρ y - ρ y * ρ x)
    (v : Fin m → ℤ_[p]) (prim : ∃ i, ¬ (p : ℤ_[p]) ∣ v i)
    (π : (Mat m p)ˣ →* H) (U D : Subgroup (Mat m p)ˣ) (sub : U ≤ D)
    (dev : ∀ u : (Mat m p)ˣ, (∃ z : Mat m p, (u : Mat m p)-1 = (p : ℤ_[p])^2 • z) → u ∈ D)
    (red : ∀ u g : (Mat m p)ˣ, (∃ z : Mat m p, (u : Mat m p)-(g : Mat m p) =
      (p : ℤ_[p])^n • z) → π u = π g)
    (logs : ∀ g ∈ U, ∃ x : M, ∃ X : Mat m p, ρ x = (p : ℤ_[p])^(2*m^2+12) • X ∧
      (∃ a : Mat m p, X = (p : ℤ_[p])^2 • a) ∧ exp (ι X) = ι (g : Mat m p))

    (E : T →+* Module.End (AlgebraicClosure ℚ_[p]) (Fin m → (AlgebraicClosure ℚ_[p])))
    (scalar : ∀ z : ℚ_[p], E (algebraMap ℚ_[p] T z) =
      algebraMap (AlgebraicClosure ℚ_[p]) (Module.End (AlgebraicClosure ℚ_[p]) (Fin m → (AlgebraicClosure ℚ_[p]))) (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) z))
    (compat : ∀ X w, E (ι X) w = X.map ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp (algebraMap ℤ_[p] ℚ_[p])) *ᵥ w)
    (forbid : ∀ W : Subgroup (Mat m p)ˣ, W ≤ D → W.map π = U.map π →
      ∀ x : Fin m → AlgebraicClosure ℚ_[p], x ≠ 0 → ¬ ∀ g ∈ W, ∃ z : AlgebraicClosure ℚ_[p],
        (g : Mat m p).map ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp (algebraMap ℤ_[p] ℚ_[p])) *ᵥ x = z • x)
    {h k : ℕ} (rowMap : Fin m → T →L[ℚ_[p]] ℚ_[p])
    (coord : ∀ j b, rowMap j (ι b) = ((b *ᵥ v) j : ℚ_[p]))
    [TopologicalSpace M] [IsTopologicalAddGroup M] [T2Space M] [ContinuousSMul ℤ_[p] M]
    {G I J : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (τ : G →* (Mat m p)ˣ) (Dg : ℕ → Subgroup G)
    (step : ∀ m, Dg (m+1) = (⁅Dg m,Dg m⁆ : Subgroup G).topologicalClosure)
    (lg : G → M) (clg : Continuous lg) (one : lg 1 = 0) (inv : ∀ x, lg x⁻¹ = -lg x)
    (base : Submodule.span ℤ_[p] (lg '' (Dg 0 : Set G)) = ⊤)
    (power : ∀ x y, A x y ∈ scaled (p : ℤ_[p]) 12 ⊤)
    (prod : ∀ x y, ∃ (t : M) (f : I → M), (2 : ℤ_[p]) • t = A (lg x) (lg y) ∧
        HasSum f (lg (x*y) - (lg x + lg y) - t) ∧
          ∀ i, Q473Plus.Exact.higherWord A p (Submodule.span ℤ_[p] {lg x,lg y}) 0 (f i))
    (words : ∀ x y, ∃ f : J → M,
      HasSum f (lg ⁅x,y⁆ - A (lg x) (lg y)) ∧
        ∀ j, Q473Plus.Exact.higherWord A p (Submodule.span ℤ_[p] {lg x,lg y}) 0 (f j))
    (initial : h = 0 → ∀ g ∈ Dg h, ∃ X, ρ (lg g) = (p : ℤ_[p])^2 • X)
    (lift : ∀ g ∈ Dg h, exp (ι (ρ (lg g))) = ι (τ g).val)
    (cong : ∀ g ∈ Dg h, ∃ X, (τ g).val - 1 = (p : ℤ_[p]) • X)
    (fixed : ∀ g ∈ Dg h, ∀ j, (p : ℤ_[p])^k ∣ ((τ g).val *ᵥ v - v) j) :
    k ≤ fastBound theory mb m * n * 2^h := by
  have sm : ∀ g ∈ Dg h, ι (ρ (lg g)) ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius := by
    intro g hg
    by_cases zero : h = 0
    · obtain ⟨X,hX⟩ := initial zero g hg
      rw [hX]
      exact small X
    have jac (x y z) : A x (A y z) = A (A x y) z + A y (A x z) := by
      apply faithful
      simp only [map_add,rep]
      noncomm_ring
    have eq := pair_derived_span A ⊤ (Module.Finite.fg_top) jac (fun x _ y _ => power x y)
      lg clg one inv Dg step base prod words h
    have mem : lg g ∈ layer A ⊤ h := eq.le (Submodule.subset_span ⟨g,hg,rfl⟩)
    have incl : layer A ⊤ h ≤ scaled (p : ℤ_[p]) 12 ⊤ := by
      cases h with
      | zero => omega
      | succ n =>
        rw [layer]
        apply Submodule.span_le.mpr
        rintro _ ⟨x,_,y,_,rfl⟩
        exact power x y
    obtain ⟨z,_,hz⟩ := incl mem
    change (p : ℤ_[p])^12 • z = lg g at hz
    rw [← hz, map_smul, show (12 : ℕ) = 2 + 10 from rfl, pow_add, mul_smul]
    exact small _
  have rank : Module.finrank ℤ_[p] M ≤ m^2 := by
    simpa [Mat, Module.finrank_matrix, sq] using LinearMap.finrank_le_finrank_of_injective faithful
  exact pair_fast_from_logs theory mb rank ι cont inj small hn A ρ faithful rep v prim
    π U D sub dev red logs _ ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).injective.comp
      (IsFractionRing.injective ℤ_[p] ℚ_[p])) E scalar compat forbid rowMap coord τ Dg step
    lg clg one inv base power prod words sm lift cong fixed

theorem fastcheck_grid_primary_intrinsic {p m : ℕ} [Fact p.Prime] {T H : Type}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    [FiniteDimensional ℚ_[p] T] [Algebra ℚ T]
    [Group H]
    (theory : ∀ r, Decomposition r) (mb : SectionTheorem)
    (ι : Mat m p →+* T) (cont : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ b : Mat m p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
        (expSeries ℚ_[p] T).radius)
    {n : ℕ} (hn : 2 ≤ n)
    (v : Fin m → ℤ_[p]) (prim : ∃ i, ¬ (p : ℤ_[p]) ∣ v i)
    (π : (Mat m p)ˣ →* H) (U D : Subgroup (Mat m p)ˣ) (sub : U ≤ D)
    (dev : ∀ u : (Mat m p)ˣ, (∃ z : Mat m p, (u : Mat m p)-1 = (p : ℤ_[p])^2 • z) → u ∈ D)
    (red : ∀ u g : (Mat m p)ˣ, (∃ z : Mat m p, (u : Mat m p)-(g : Mat m p) =
      (p : ℤ_[p])^n • z) → π u = π g)
    (E : T →+* Module.End (AlgebraicClosure ℚ_[p]) (Fin m → (AlgebraicClosure ℚ_[p])))
    (scalar : ∀ z : ℚ_[p], E (algebraMap ℚ_[p] T z) =
      algebraMap (AlgebraicClosure ℚ_[p]) (Module.End (AlgebraicClosure ℚ_[p]) (Fin m → (AlgebraicClosure ℚ_[p]))) (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) z))
    (compat : ∀ X w, E (ι X) w = X.map ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp (algebraMap ℤ_[p] ℚ_[p])) *ᵥ w)
    (forbid : ∀ W : Subgroup (Mat m p)ˣ, W ≤ D → W.map π = U.map π →
      ∀ x : Fin m → AlgebraicClosure ℚ_[p], x ≠ 0 → ¬ ∀ g ∈ W, ∃ z : AlgebraicClosure ℚ_[p],
        (g : Mat m p).map ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp (algebraMap ℤ_[p] ℚ_[p])) *ᵥ x = z • x)
    {h k : ℕ} (rowMap : Fin m → T →L[ℚ_[p]] ℚ_[p])
    (coord : ∀ j b, rowMap j (ι b) = ((b *ᵥ v) j : ℚ_[p]))
    {I J : Type}
    (X : U → Mat m p) (contX : Continuous X)
    (deep : ∀ g, ∃ a, X g = (p : ℤ_[p])^2 • a)
    (expX : ∀ g, exp (ι (X g)) = ι g.val.val)
    (level : ∀ g : U, ∃ a, g.val.val - 1 = (p : ℤ_[p])^2 • a)
    (B : Mat m p →ₗ[ℤ_[p]] Mat m p →ₗ[ℤ_[p]] Mat m p)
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
    k ≤ fastBound theory mb m * n * 2^h := by
  let L := logGrid U X
  have sm (g : U) : ι (X g) ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius := by
    obtain ⟨a,ha⟩ := deep g
    rw [ha]
    exact small _
  have rank : Module.finrank ℤ_[p] (Mat m p) ≤ m^2 := by
    simp [Mat,Module.finrank_matrix,sq]
  have power : ∀ a ∈ L, ∀ b ∈ L, B a b ∈ scaled (p : ℤ_[p]) 12 L :=
    Q473Plus.Exact.log_lattice_power ι cont inj _ rank
      ((Units.coeHom (Mat m p)).comp U.subtype) X level sm expX B br
  obtain ⟨one,inv⟩ := logGrid_inverse U X ι inj small deep expX
  have powX := fun g => logGrid_power U X ι inj small deep expX g (2*m^2+12)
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
  have hpow (g : U) : g^(p^(2*m^2+12)) ∈ G := by
    change X (g^(p^(2*m^2+12))) ∈ L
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
  refine fastcheck_pair_primary_depth theory mb ι cont inj small hn A L.subtype
    L.subtype_injective (fun x y => br x.val y.val) v prim π U D sub dev red logs
    E scalar compat forbid rowMap coord (U.subtype.comp G.subtype) Dg step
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

theorem fastcheck_grid_primary_disk {p m : ℕ} [Fact p.Prime] {T H : Type}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    [FiniteDimensional ℚ_[p] T] [Algebra ℚ T]
    [Group H]
    (theory : ∀ r, Decomposition r) (mb : SectionTheorem)
    (ι : Mat m p →+* T) (cont : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ b : Mat m p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
        (expSeries ℚ_[p] T).radius)
    {n : ℕ} (hn : 2 ≤ n)
    (v : Fin m → ℤ_[p]) (prim : ∃ i, ¬ (p : ℤ_[p]) ∣ v i)
    (π : (Mat m p)ˣ →* H) (U D : Subgroup (Mat m p)ˣ) (sub : U ≤ D)
    (dev : ∀ u : (Mat m p)ˣ, (∃ z : Mat m p, (u : Mat m p)-1 = (p : ℤ_[p])^2 • z) → u ∈ D)
    (red : ∀ u g : (Mat m p)ˣ, (∃ z : Mat m p, (u : Mat m p)-(g : Mat m p) =
      (p : ℤ_[p])^n • z) → π u = π g)
    (E : T →+* Module.End (AlgebraicClosure ℚ_[p]) (Fin m → (AlgebraicClosure ℚ_[p])))
    (scalar : ∀ z : ℚ_[p], E (algebraMap ℚ_[p] T z) =
      algebraMap (AlgebraicClosure ℚ_[p]) (Module.End (AlgebraicClosure ℚ_[p]) (Fin m → (AlgebraicClosure ℚ_[p]))) (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) z))
    (compat : ∀ X w, E (ι X) w = X.map ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp (algebraMap ℤ_[p] ℚ_[p])) *ᵥ w)
    (forbid : ∀ W : Subgroup (Mat m p)ˣ, W ≤ D → W.map π = U.map π →
      ∀ x : Fin m → AlgebraicClosure ℚ_[p], x ≠ 0 → ¬ ∀ g ∈ W, ∃ z : AlgebraicClosure ℚ_[p],
        (g : Mat m p).map ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp (algebraMap ℤ_[p] ℚ_[p])) *ᵥ x = z • x)
    {h k : ℕ} (rowMap : Fin m → T →L[ℚ_[p]] ℚ_[p])
    (coord : ∀ j b, rowMap j (ι b) = ((b *ᵥ v) j : ℚ_[p]))
    [Module ℤ_[p] T] [IsScalarTower ℤ_[p] ℚ_[p] T] [Module.IsTorsionFree ℤ_[p] T]
    [ContinuousSMul ℤ_[p] T] [IsUltrametricDist T]
    (bound : ∀ b : Mat m p, ‖ι ((p : ℤ_[p])^2 • b)‖ ≤ ((p : ℝ)⁻¹)^2)
    (ref : FreeLieReferences p)
    (X : U → Mat m p) (contX : Continuous X)
    (deep : ∀ g, ∃ a, X g = (p : ℤ_[p])^2 • a)
    (expX : ∀ g, exp (ι (X g)) = ι g.val.val)
    (level : ∀ g : U, ∃ a, g.val.val - 1 = (p : ℤ_[p])^2 • a)
    (B : Mat m p →ₗ[ℤ_[p]] Mat m p →ₗ[ℤ_[p]] Mat m p)
    (br : ∀ x y, B x y = x*y-y*x)
    (fixed : ∀ g ∈ Subgroup.derivedSeries U h,
      ∀ j, (p : ℤ_[p])^k ∣ ((g.val.val *ᵥ v - v) j)) :
    k ≤ fastBound theory mb m * n * 2^h := by
  let L := logGrid U X
  have sm (g : U) : ι (X g) ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius := by
    obtain ⟨a,ha⟩ := deep g
    rw [ha]
    exact small _
  have rank : Module.finrank ℤ_[p] (Mat m p) ≤ m^2 := by
    simp [Mat,Module.finrank_matrix,sq]
  have power : ∀ a ∈ L, ∀ b ∈ L, B a b ∈ scaled (p : ℤ_[p]) 12 L :=
    Q473Plus.Exact.log_lattice_power ι cont inj _ rank
      ((Units.coeHom (Mat m p)).comp U.subtype) X level sm expX B br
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
    change (p : ℤ_[p])^(2*m^2+12) • z = x.val at e
    rw [← e,show 2*m^2+12 = 2+(2*m^2+10) by omega,pow_add,mul_smul]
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
  refine fastcheck_grid_primary_intrinsic (I := I) (J := J) theory mb ι cont inj small hn v prim π U D sub dev red
    E scalar compat forbid rowMap coord X contX deep expX level B br ?_ ?_ fixed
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

theorem fastcheck_grid_from_level {p m : ℕ} [Fact p.Prime] {T H : Type}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    [FiniteDimensional ℚ_[p] T] [Algebra ℚ T]
    [Group H]
    (theory : ∀ r, Decomposition r) (mb : SectionTheorem)
    (ι : Mat m p →+* T) (cont : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ b : Mat m p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
        (expSeries ℚ_[p] T).radius)
    {n : ℕ} (hn : 2 ≤ n)
    (v : Fin m → ℤ_[p]) (prim : ∃ i, ¬ (p : ℤ_[p]) ∣ v i)
    (π : (Mat m p)ˣ →* H) (U D : Subgroup (Mat m p)ˣ) (sub : U ≤ D)
    (dev : ∀ u : (Mat m p)ˣ, (∃ z : Mat m p, (u : Mat m p)-1 = (p : ℤ_[p])^2 • z) → u ∈ D)
    (red : ∀ u g : (Mat m p)ˣ, (∃ z : Mat m p, (u : Mat m p)-(g : Mat m p) =
      (p : ℤ_[p])^n • z) → π u = π g)
    (E : T →+* Module.End (AlgebraicClosure ℚ_[p]) (Fin m → (AlgebraicClosure ℚ_[p])))
    (scalar : ∀ z : ℚ_[p], E (algebraMap ℚ_[p] T z) =
      algebraMap (AlgebraicClosure ℚ_[p]) (Module.End (AlgebraicClosure ℚ_[p]) (Fin m → (AlgebraicClosure ℚ_[p]))) (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) z))
    (compat : ∀ X w, E (ι X) w = X.map ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp (algebraMap ℤ_[p] ℚ_[p])) *ᵥ w)
    (forbid : ∀ W : Subgroup (Mat m p)ˣ, W ≤ D → W.map π = U.map π →
      ∀ x : Fin m → AlgebraicClosure ℚ_[p], x ≠ 0 → ¬ ∀ g ∈ W, ∃ z : AlgebraicClosure ℚ_[p],
        (g : Mat m p).map ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp (algebraMap ℤ_[p] ℚ_[p])) *ᵥ x = z • x)
    {h k : ℕ} (rowMap : Fin m → T →L[ℚ_[p]] ℚ_[p])
    (coord : ∀ j b, rowMap j (ι b) = ((b *ᵥ v) j : ℚ_[p]))
    [Module ℤ_[p] T] [IsScalarTower ℤ_[p] ℚ_[p] T] [Module.IsTorsionFree ℤ_[p] T]
    [ContinuousSMul ℤ_[p] T] [IsUltrametricDist T]
    (bound : ∀ b : Mat m p, ‖ι ((p : ℤ_[p])^2 • b)‖ ≤ ((p : ℝ)⁻¹)^2)
    (ref : FreeLieReferences p)
    (level : ∀ g : U, ∃ a, g.val.val - 1 = (p : ℤ_[p])^2 • a)
    (fixed : ∀ g ∈ Subgroup.derivedSeries U h,
      ∀ j, (p : ℤ_[p])^k ∣ ((g.val.val *ᵥ v - v) j)) :
    k ≤ fastBound theory mb m * n * 2^h := by
  obtain ⟨X,contX,deep,expX⟩ := grid_log_exists ι cont inj small U level
  exact fastcheck_grid_primary_disk theory mb ι cont inj small hn v prim π U D sub dev red
    E scalar compat forbid rowMap coord bound ref X contX deep expX level
    (Words.matrixBracket ℤ_[p] _) (fun _ _ => rfl) fixed

theorem fastcheck_grid_reduction {p m : ℕ} [Fact p.Prime] {T : Type}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    [FiniteDimensional ℚ_[p] T] [Algebra ℚ T]
    (theory : ∀ r, Decomposition r) (mb : SectionTheorem)
    (ι : Mat m p →+* T) (cont : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ b : Mat m p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
        (expSeries ℚ_[p] T).radius)
    {n : ℕ} (hn : 2 ≤ n)
    (v : Fin m → ℤ_[p]) (prim : ∃ i, ¬ (p : ℤ_[p]) ∣ v i)
    (U : Subgroup (Mat m p)ˣ)
    (E : T →+* Module.End (AlgebraicClosure ℚ_[p]) (Fin m → (AlgebraicClosure ℚ_[p])))
    (scalar : ∀ z : ℚ_[p], E (algebraMap ℚ_[p] T z) =
      algebraMap (AlgebraicClosure ℚ_[p]) (Module.End (AlgebraicClosure ℚ_[p]) (Fin m → (AlgebraicClosure ℚ_[p]))) (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) z))
    (compat : ∀ X w, E (ι X) w = X.map ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp (algebraMap ℤ_[p] ℚ_[p])) *ᵥ w)
    (forbid : ∀ W : Subgroup (Mat m p)ˣ, (∀ w : W, ∃ a, w.val.val - 1 = (p : ℤ_[p])^2 • a) →
      W.map (Units.map ((PadicInt.toZModPow (p := p) n).mapMatrix (m := Fin m)).toMonoidHom) =
        U.map (Units.map ((PadicInt.toZModPow (p := p) n).mapMatrix (m := Fin m)).toMonoidHom) →
      ∀ x : Fin m → AlgebraicClosure ℚ_[p], x ≠ 0 → ¬ ∀ g ∈ W, ∃ z : AlgebraicClosure ℚ_[p],
        (g : Mat m p).map ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp (algebraMap ℤ_[p] ℚ_[p])) *ᵥ x = z • x)
    {h k : ℕ} (rowMap : Fin m → T →L[ℚ_[p]] ℚ_[p])
    (coord : ∀ j b, rowMap j (ι b) = ((b *ᵥ v) j : ℚ_[p]))
    [Module ℤ_[p] T] [IsScalarTower ℤ_[p] ℚ_[p] T] [Module.IsTorsionFree ℤ_[p] T]
    [ContinuousSMul ℤ_[p] T] [IsUltrametricDist T]
    (bound : ∀ b : Mat m p, ‖ι ((p : ℤ_[p])^2 • b)‖ ≤ ((p : ℝ)⁻¹)^2)
    (ref : FreeLieReferences p)
    (level : ∀ g : U, ∃ a, g.val.val - 1 = (p : ℤ_[p])^2 • a)
    (fixed : ∀ g ∈ Subgroup.derivedSeries U h,
      ∀ j, (p : ℤ_[p])^k ∣ ((g.val.val *ᵥ v - v) j)) :
    k ≤ fastBound theory mb m * n * 2^h := by
  let f := PadicInt.toZModPow (p := p) n
  let π := Units.map (f.mapMatrix (m := Fin m)).toMonoidHom
  have iff (u g : (Mat m p)ˣ) :
      π u = π g ↔ ∀ i k, (p : ℤ_[p])^n ∣ u.val i k - g.val i k := by
    rw [Units.ext_iff,← Matrix.ext_iff]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro k
    change f (u.val i k) = f (g.val i k) ↔ _
    rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker]
    unfold f
    rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
  refine fastcheck_grid_from_level theory mb ι cont inj small hn v prim π U ⊤ le_top
    (fun _ _ => Subgroup.mem_top _) ?_ E scalar compat ?forbidAll rowMap coord bound ref level fixed
  · rintro u g ⟨z,e⟩
    apply (iff u g).mpr
    intro i k
    exact ⟨z i k,congrArg (fun A => A i k) e⟩
  · intro W _ he
    refine forbid W ?_ he
    intro w
    have hw : π w.val ∈ U.map π := he ▸ (show π w.val ∈ W.map π from ⟨_,w.property,rfl⟩)
    obtain ⟨u,hu,eq⟩ := hw
    obtain ⟨a,ha⟩ := level ⟨u,hu⟩
    have hd (i j : Fin m) : (p : ℤ_[p])^2 ∣ (w.val.val - u.val) i j :=
      dvd_trans (pow_dvd_pow _ hn) ((iff _ _).mp eq.symm i j)
    choose b hb using hd
    have e : w.val.val - u.val = (p : ℤ_[p])^2 • (of b : Mat m p) := by
      apply Matrix.ext; intro i j
      exact hb i j
    refine ⟨of b + a, ?_⟩
    change u.val - 1 = _ at ha
    rw [smul_add, ← e, ← ha, sub_add_sub_cancel]

theorem fastcheck_grid_matrix {p m : ℕ} [Fact p.Prime]
    (theory : ∀ r, Decomposition r) (mb : SectionTheorem)
    {n : ℕ} (hn : 2 ≤ n)
    (v : Fin m → ℤ_[p]) (prim : ∃ i, ¬ (p : ℤ_[p]) ∣ v i)
    (U : Subgroup (Mat m p)ˣ)
    (forbid : ∀ W : Subgroup (Mat m p)ˣ, (∀ w : W, ∃ a, w.val.val - 1 = (p : ℤ_[p])^2 • a) →
      W.map (Units.map ((PadicInt.toZModPow (p := p) n).mapMatrix (m := Fin m)).toMonoidHom) =
        U.map (Units.map ((PadicInt.toZModPow (p := p) n).mapMatrix (m := Fin m)).toMonoidHom) →
      ∀ x : Fin m → AlgebraicClosure ℚ_[p], x ≠ 0 → ¬ ∀ g ∈ W, ∃ z : AlgebraicClosure ℚ_[p],
        (g : Mat m p).map ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp (algebraMap ℤ_[p] ℚ_[p])) *ᵥ x = z • x)
    {h k : ℕ}
    (ref : FreeLieReferences p)
    (level : ∀ g : U, ∃ a, g.val.val - 1 = (p : ℤ_[p])^2 • a)
    (fixed : ∀ g ∈ Subgroup.derivedSeries U h,
      ∀ j, (p : ℤ_[p])^k ∣ ((g.val.val *ᵥ v - v) j)) :
    k ≤ fastBound theory mb m * n * 2^h := by
  let modT : Module ℤ_[p] (WeightEnd p m) := Module.compHom (WeightEnd p m) (algebraMap ℤ_[p] ℚ_[p])
  let towerT : IsScalarTower ℤ_[p] ℚ_[p] (WeightEnd p m) := ⟨fun a b c => by
    change (algebraMap ℤ_[p] ℚ_[p] a * b) • c = algebraMap ℤ_[p] ℚ_[p] a • b • c
    rw [mul_smul]⟩
  let contT : ContinuousSMul ℤ_[p] (WeightEnd p m) := by
    constructor
    change Continuous (fun z : ℤ_[p] × (WeightEnd p m) => (z.1 : ℚ_[p]) • z.2)
    exact (continuous_subtype_val.comp continuous_fst).smul continuous_snd
  have ultra : IsUltrametricDist (WeightEnd p m) := by
    constructor
    intro x y z
    simp only [dist_eq_norm]
    rw [show x-z = x-y+(y-z) by abel]
    apply ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg _))
    intro a
    rw [add_apply,max_mul_of_nonneg _ _ (norm_nonneg _)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max
      ((x-y).le_opNorm a) ((y-z).le_opNorm a))
  obtain ⟨E,s,c⟩ := grid_scalar_extension (matrixOperator m p) matrixOperator_apply
  exact @fastcheck_grid_reduction p m _ (WeightEnd p m) _ _ _ _ _ theory mb (matrixOperator m p) (weightOperator_continuous _ _)
    (weightOperator_injective _ _) (weightOperator_small _ _) n hn v prim U E s c forbid h k (matrixRowMap v) (matrixRowMap_coord v) modT towerT (@Module.IsTorsionFree.trans_faithfulSMul ℤ_[p] ℚ_[p] (WeightEnd p m) _ _ _ _ _ _ _ _ modT _ towerT) contT ultra (grid_operator_inputs p _).2 ref level fixed

end Q473Plus.Lie.Grid.Model
