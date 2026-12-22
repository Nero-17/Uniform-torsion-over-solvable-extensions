import Q473Plus.Lie.LogCorrection
import Q473Plus.Lie.ClosedSpanEq
open scoped commutatorElement
namespace Q473Plus.Lie.Grid.Model
open Greenberg Matrix NormedSpace Q473Plus.Exact Q473Plus.Exact.Words
set_option maxHeartbeats 1800000
theorem log_grid_image {p m : ℕ} [Fact p.Prime] {T : Type} [NormedRing T]
    [NormedAlgebra ℚ_[p] T] [CompleteSpace T] [FiniteDimensional ℚ_[p] T] [Algebra ℚ T]
    (ι : Mat m p →+* T) (cont : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ b : Mat m p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
        (expSeries ℚ_[p] T).radius)
    (U : Subgroup (Mat m p)ˣ) [CompactSpace U]
    [Module ℤ_[p] T] [IsScalarTower ℤ_[p] ℚ_[p] T] [Module.IsTorsionFree ℤ_[p] T]
    [ContinuousSMul ℤ_[p] T] [IsUltrametricDist T]
    (bound : ∀ b : Mat m p, ‖ι ((p : ℤ_[p])^2 • b)‖ ≤ ((p : ℝ)⁻¹)^2)
    (ref : FreeLieReferences p)
    (X : U → Mat m p) (contX : Continuous X)
    (deep : ∀ g, ∃ a, X g = (p : ℤ_[p])^2 • a)
    (expX : ∀ g, exp (ι (X g)) = ι g.val.val)
    (level : ∀ g : U, ∃ a, g.val.val - 1 = (p : ℤ_[p])^2 • a)
    (B : Mat m p →ₗ[ℤ_[p]] Mat m p →ₗ[ℤ_[p]] Mat m p)
    (br : ∀ x y, B x y = x*y-y*x) :
    (∀ a ∈ logGrid U X, ∀ b ∈ logGrid U X, B a b ∈ scaled (p : ℤ_[p]) 12 (logGrid U X)) ∧
    ∀ h z, z ∈ layer B (logGrid U X) h →
      ∃ g ∈ (Subgroup.derivedSeries U h).topologicalClosure, exp (ι z) = ι g.val.val := by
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
  refine ⟨power,?_⟩
  have powX := fun g => logGrid_power U X ι inj small deep expX g (2*m^2+12)
  let G : Subgroup U := {
    carrier := {g | X g ∈ L}
    one_mem' := show X 1 ∈ L by rw [one]; exact L.zero_mem
    inv_mem' := fun {g} hg => show X g⁻¹ ∈ L by rw [inv]; exact L.neg_mem hg
    mul_mem' := by
      intro x y hx hy
      obtain ⟨z,t,f,he,_⟩ := (series ⟨X x,hx⟩ ⟨X y,hy⟩).1
      have ez : z.val = X (x*y) := identify z _ (by
        rw [he]
        change exp (ι (X x)) * exp (ι (X y)) = _
        rw [expX,expX,← map_mul]
        rfl)
      change X (x*y) ∈ L
      exact ez ▸ z.property }
  have inside : ∀ g ∈ G, X g ∈ L := fun _ hg => hg
  have hpow (g : U) : g^(p^(2*m^2+12)) ∈ G := by
    change X (g^(p^(2*m^2+12))) ∈ L
    rw [powX]
    exact ⟨X g,Submodule.subset_span ⟨g,rfl⟩,rfl⟩
  obtain ⟨logs,base,initial,lift,cong⟩ := logGrid_data U X ι deep expX G inside hpow powX level
  let lg : G → L := fun g => ⟨X g.val,inside _ g.property⟩
  let Dg : ℕ → Subgroup G := fun m => (Subgroup.derivedSeries G m).topologicalClosure
  have step (n : ℕ) : Dg (n+1) = (⁅Dg n,Dg n⁆ : Subgroup G).topologicalClosure := by
    exact Q473Plus.Exact.derived_closed_step G n
  have start : Dg 0 = ⊤ := by
    rw [show Dg 0 = (⊤ : Subgroup G).topologicalClosure from rfl]
    exact top_unique (Subgroup.le_topologicalClosure _)
  have cg : IsClosed (G : Set U) :=
    (Submodule.isCompact_of_fg (IsNoetherian.noetherian L)).isClosed.preimage contX
  let : CompactSpace G := isCompact_iff_compactSpace.mp cg.isCompact
  have clg : Continuous lg := (contX.comp continuous_subtype_val).subtype_mk _
  have jac (x y z : L) : A x (A y z) = A (A x y) z + A y (A x z) := by
    apply Subtype.ext
    change B x.val (B y.val z.val) = B (B x.val y.val) z.val + B y.val (B x.val z.val)
    simp only [br]
    noncomm_ring
  have alt (x : L) : A x x = 0 := by
    apply Subtype.ext
    change B x.val x.val = 0
    rw [br,sub_self]
  have mul (x y : G) : ∃ (t : L) (f : I → L), (2 : ℤ_[p]) • t = A (lg x) (lg y) ∧
      HasSum f (lg (x*y) - (lg x + lg y) - t) ∧
      ∀ i, higherWord A p (Submodule.span ℤ_[p] {lg x,lg y}) 0 (f i) := by
    obtain ⟨z,t,f,he,ht,hs,hf⟩ := (series (lg x) (lg y)).1
    have ez : z = lg (x*y) := Subtype.ext (identify z (x.val*y.val) (by
      rw [he]
      change exp (ι (X x.val)) * exp (ι (X y.val)) = _
      rw [expX,expX,← map_mul]
      rfl))
    exact ⟨t,f,ht,ez ▸ hs,hf⟩
  have comm (x y : G) : ∃ f : J → L, HasSum f (lg ⁅x,y⁆ - A (lg x) (lg y)) ∧
      ∀ i, higherWord A p (Submodule.span ℤ_[p] {lg x,lg y}) 0 (f i) := by
    obtain ⟨z,f,he,hs,hf⟩ := (series (lg x) (lg y)).2
    have ez : z = lg ⁅x,y⁆ := Subtype.ext (identify z ⁅x.val,y.val⁆ (by
      rw [he]
      change exp (ι (X x.val)) * exp (ι (X y.val)) * exp (-ι (X x.val)) * exp (-ι (X y.val)) = _
      rw [← map_neg,← map_neg,← inv,← inv,expX,expX,expX,expX,← map_mul,← map_mul,← map_mul]
      rfl))
    exact ⟨f,ez ▸ hs,hf⟩
  intro h z hz
  have span := pair_derived_span A ⊤ Module.Finite.fg_top jac (fun x _ y _ => pow x y)
    lg clg (Subtype.ext one) (fun x => Subtype.ext (inv x.val)) Dg step
    (by rw [start]; exact base) mul comm h
  have strong (i : ℕ) : ∀ x ∈ layer A ⊤ i, ∀ y ∈ layer A ⊤ i,
      A x y ∈ scaled (p : ℤ_[p]) 12 (layer A ⊤ i) := by
    induction i with
    | zero => exact fun x _ y _ => pow x y
    | succ i ih => exact derived_power A (layer A ⊤ i) _ jac ih
  have img : lg '' (Dg h : Set G) = (layer A ⊤ h : Set L) := by
    refine closed_span_eq _ (IsNoetherian.noetherian _) _
      (((Subgroup.isClosed_topologicalClosure _).isCompact.image clg).isClosed)
      ⟨1,(Dg h).one_mem,Subtype.ext one⟩ span ?_ ?_
    · rintro _ ⟨g,hg,rfl⟩ n
      exact ⟨g^(p^n),(Dg h).pow_mem hg _,Subtype.ext (logGrid_power U X ι inj small deep expX g.val n)⟩
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ n hn
      obtain ⟨t,f,ht,hs,hf⟩ := mul x y
      exact ⟨lg (x*y),⟨x*y,(Dg h).mul_mem hx hy,rfl⟩,
        log_correction A _ (IsNoetherian.noetherian _) jac alt (strong h) n _ _ _ t
          (span ▸ Submodule.subset_span ⟨x,hx,rfl⟩) hn ht f hs hf⟩
  have incl (i : ℕ) : layer B L i ≤ (layer A ⊤ i).map L.subtype := by
    induction i with
    | zero => exact fun x hx => ⟨⟨x,hx⟩,Submodule.mem_top,rfl⟩
    | succ i ih =>
      rw [layer]
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,y,hy,rfl⟩
      obtain ⟨a,ha,rfl⟩ := ih hx
      obtain ⟨b,hb,rfl⟩ := ih hy
      exact ⟨A a b,bracket_mem A _ ha hb,rfl⟩
  obtain ⟨w,hw,rfl⟩ := incl h hz
  obtain ⟨g,hg,rfl⟩ := (show w ∈ lg '' (Dg h : Set G) by rw [img]; exact hw)
  have subcl : closure (Subgroup.derivedSeries G h : Set G) ⊆
      G.subtype ⁻¹' closure (Subgroup.derivedSeries U h : Set U) := by
    apply closure_minimal _ (isClosed_closure.preimage (show Continuous G.subtype from continuous_subtype_val))
    intro z hz
    exact subset_closure (Subgroup.map_derivedSeries_le_derivedSeries G.subtype h ⟨z,hz,rfl⟩)
  exact ⟨g.val,subcl hg,expX g.val⟩

theorem log_grid_matrix {p m : ℕ} [Fact p.Prime] (U : Subgroup (Mat m p)ˣ)
    (closed : IsClosed (U : Set (Mat m p)ˣ)) (ref : FreeLieReferences p)
    (level : ∀ g : U, ∃ a, g.val.val - 1 = (p : ℤ_[p])^2 • a) :
    ∃ X : U → Mat m p, Continuous X ∧
      (∀ g, ∃ a, X g = (p : ℤ_[p])^2 • a) ∧
      (∀ g, exp (matrixOperator m p (X g)) = matrixOperator m p g.val.val) ∧
      (∀ a ∈ logGrid U X, ∀ b ∈ logGrid U X, a*b-b*a ∈ scaled (p : ℤ_[p]) 12 (logGrid U X)) ∧
      ∀ h z, z ∈ layer (Words.matrixBracket ℤ_[p] _) (logGrid U X) h →
        ∃ g ∈ (Subgroup.derivedSeries U h).topologicalClosure,
          exp (matrixOperator m p z) = matrixOperator m p g.val.val := by
  let : CompactSpace (Mat m p) := inferInstanceAs (CompactSpace (Fin m → Fin m → ℤ_[p]))
  let : CompactSpace U := isCompact_iff_compactSpace.mp closed.isCompact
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
  obtain ⟨X,cx,deep,ex⟩ := grid_log_exists (matrixOperator m p) (weightOperator_continuous _ _)
    (weightOperator_injective _ _) (weightOperator_small _ _) U level
  refine ⟨X,cx,deep,ex,?_⟩
  exact @log_grid_image p m _ (WeightEnd p m) _ _ _ _ _ (matrixOperator m p)
    (weightOperator_continuous _ _) (weightOperator_injective _ _) (weightOperator_small _ _) U _
    modT towerT (@Module.IsTorsionFree.trans_faithfulSMul ℤ_[p] ℚ_[p] (WeightEnd p m) _ _ _ _ _ _ _ _ modT _ towerT) contT ultra
    (grid_operator_inputs p _).2 ref X cx deep ex level (Words.matrixBracket ℤ_[p] _) (fun _ _ => rfl)
end Q473Plus.Lie.Grid.Model
