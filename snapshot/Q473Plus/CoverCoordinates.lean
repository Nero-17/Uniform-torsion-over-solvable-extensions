import Q473Plus.Cad.BettiCharts
open MvPolynomial Set
namespace Q473Plus.Cad
variable {k S P : Type} [Field k] [CommRing S] [Algebra k S]
  [Field P] [Algebra S P] [Algebra k P] [IsScalarTower k S P] [IsFractionRing S P]

theorem cover_generic_coordinates {n : ℕ} (a : Fin n → S)
    (gen : Algebra.adjoin k (Set.range a) = ⊤) :
    Function.Surjective (aeval (R := k) a) ∧
    RingHom.ker (aeval (R := k) a).toRingHom =
      RingHom.ker (aeval (R := k) (fun i => algebraMap S P (a i))) ∧
    IntermediateField.adjoin k (Set.range (fun i => algebraMap S P (a i))) = ⊤ := by
  let ξ := fun i => algebraMap S P (a i)
  have sur : Function.Surjective (aeval (R := k) a) := by
    rw [Algebra.adjoin_range_eq_range_aeval] at gen
    intro s
    change s ∈ (aeval (R := k) a).range
    rw [gen]; trivial
  have comp : (IsScalarTower.toAlgHom k S P).comp (aeval a) = aeval ξ := by
    ext i
    simp [ξ]
  have ev (q : MvPolynomial (Fin n) k) :
      algebraMap S P (aeval a q) = aeval ξ q := DFunLike.congr_fun comp q
  refine ⟨sur,?_,?_⟩
  · ext q
    change aeval a q = 0 ↔ aeval ξ q = 0
    rw [← ev,← (IsFractionRing.injective S P).eq_iff (a := aeval a q) (b := 0), map_zero]
  · let W := IntermediateField.adjoin k (Set.range ξ)
    have mem (s : S) : algebraMap S P s ∈ W := by
      obtain ⟨q,rfl⟩ := sur s
      rw [ev]
      have sub : Algebra.adjoin k (Set.range ξ) ≤ W.toSubalgebra :=
        Algebra.adjoin_le (IntermediateField.subset_adjoin k _)
      rw [Algebra.adjoin_range_eq_range_aeval] at sub
      exact sub (show aeval ξ q ∈ (aeval (R := k) ξ).range from ⟨q,rfl⟩)
    apply top_unique
    intro z _
    obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective S z
    exact W.div_mem (mem x) (mem y)

variable {F R G Y : Type} [Field F] [Algebra F k] [CommRing R] [Algebra R S] [Group G]

theorem cover_fiber_coordinates (K : IntermediateField F k)
    (T : Subgroup G) (L : Y → Subgroup G) (base : Y → R →+* k)
    {n : ℕ} (a : Fin n → S)
    (gen : Algebra.adjoin k (Set.range a) = ⊤)
    (fib : ∀ x, ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B)
      (y : B →ₐ[K] k) (σ : (k ≃ₐ[K] k) →* G)
      (v : S →ₐ[k] k) (esc : (B →ₐ[K] k) ≃ (G ⧸ T)),
      σ.range ≤ L x ∧ esc y = ((1 : G) : G ⧸ T) ∧
      (∀ ω : k ≃ₐ[K] k, esc ((ω.toAlgHom).comp y) = (σ ω : G) • ((1 : G) : G ⧸ T)) ∧
      (∀ r, v (algebraMap R S r) = base x r) ∧
      (∀ i, v (a i) ∈ y.range)) :
    ∃ (ξ : Fin n → P) (q : MvPolynomial (Fin n) k →+* S),
        IntermediateField.adjoin k (Set.range ξ) = ⊤ ∧
        Function.Surjective q ∧ RingHom.ker q = RingHom.ker (aeval (R := k) ξ) ∧
    (∀ x, ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B)
      (_ : MulAction G (B →ₐ[K] k)) (y : B →ₐ[K] k) (σ : (k ≃ₐ[K] k) →* G)
      (v : S →+* k) (c : Fin n → B),
      σ.range ≤ L x ∧ (∀ g : G, g ∈ T ↔ g • y = y) ∧
      (∀ ω : k ≃ₐ[K] k, ∀ b, ω (y b) = (σ ω • y) b) ∧
      (∀ r, v (algebraMap R S r) = base x r) ∧
      (∀ i, v (q (MvPolynomial.X i)) = y (c i)) ∧ (∀ r, v (q (MvPolynomial.C r)) = r)) := by
  obtain ⟨sur,ker,h⟩ := cover_generic_coordinates (P := P) a gen
  refine ⟨_,_,h,sur,ker,?_⟩
  intro x
  obtain ⟨B,br,ba,y,σ,v,esc,hs,hy,hw,hp,hc⟩ := fib x
  let act : MulAction G (B →ₐ[K] k) :=
    { smul := fun g z => esc.symm (g • esc z)
      one_smul := by
        intro z
        change esc.symm ((1 : G) • esc z) = z
        rw [one_smul,esc.symm_apply_apply]
      mul_smul := by
        intro g h z
        change esc.symm ((g*h) • esc z) = esc.symm (g • esc (esc.symm (h • esc z)))
        rw [esc.apply_symm_apply,mul_smul] }
  have ha (g : G) (z : B →ₐ[K] k) : esc (g • z) = g • esc z := esc.apply_symm_apply _
  have ht (g : G) : g ∈ T ↔ g • y = y := by
    rw [← esc.injective.eq_iff,ha,hy]
    change g ∈ T ↔ ((g * 1 : G) : G ⧸ T) = ((1 : G) : G ⧸ T)
    rw [mul_one,eq_comm,QuotientGroup.eq,inv_one,one_mul]
  have he (ω : k ≃ₐ[K] k) (b : B) : ω (y b) = (σ ω • y) b := by
    have h : ω.toAlgHom.comp y = σ ω • y := esc.injective (by rw [hw,ha,hy])
    exact DFunLike.congr_fun h b
  have lifts (i : Fin n) : ∃ b : B, y b = v (a i) := hc i
  choose c eq using lifts
  refine ⟨B,br,ba,act,y,σ,v.toRingHom,c,hs,ht,he,hp,?_,?_⟩
  · intro i
    change v (aeval a (MvPolynomial.X i : MvPolynomial (Fin n) k)) = _
    rw [aeval_X,eq]
  · intro r
    change v (aeval a (MvPolynomial.C r)) = _
    rw [aeval_C,v.commutes]; rfl
end Q473Plus.Cad
open UniformBombieriLang.BirationalTypes
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial Set Filter Topology NormedSpace TopologicalSpace
namespace Q473Plus.Cad
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C X : Type} [TopologicalSpace C] [NoetherianSpace C]



theorem tower_change_output {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {T : ℕ → Subgroup G}
    {P Q : ℕ → ℝ → Prop} (h : Volume.GeometricTower p T P)
    (step : ∀ j v, P j v → Q j v) : Volume.GeometricTower p T Q := by
  cases h with
  | betti ρ he hr H eq u br range f hbr span dense models =>
    refine .betti ρ he hr H eq u br range f hbr span dense ?_
    filter_upwards [models] with b hb
    intro stab
    obtain ⟨v,geo,hv⟩ := hb stab
    refine ⟨v,geo,?_⟩
    filter_upwards [hv] with j hj
    exact step _ _ hj

def AffineBettiCharts {A : Type} [Group A] (p : ℕ) [Fact p.Prime] (I : Type) [DecidableEq I] [Fintype I] (pt : X → C) (M : X → Subgroup A)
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
    (∀ T : ℕ → Subgroup G, Antitone T →
      (∀ j, IsClosed (T j : Set G)) → (∀ j, (T j).FiniteIndex) →
      (∀ j, ∀ g : G, ∃ y ∈ T j, y⁻¹ * g ∈ D) →
      Tendsto (fun j => ((T j).comap D.subtype).index) atTop atTop →
      Volume.GeometricTower p (fun j => (T j).comap D.subtype) (fun j vol =>
      ∃ (n : ℕ) (S : Type) (_ : CommRing S) (_ : IsDomain S)
        (_ : Algebra R S) (_ : Module.Finite R S)
        (P : Type) (_ : Field P) (_ : Algebra k P)
        (_ : Algebra k S) (_ : Algebra S P) (_ : IsScalarTower k S P) (_ : IsFractionRing S P)
        (a : Fin n → S) (W : IntermediateField k P),
        Algebra.adjoin k (Set.range a) = ⊤ ∧
        W.FG ∧ W ≠ ⊥ ∧ Volume.PluricanonicalGrowth k W vol ∧
    (∀ x, ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B)
      (y : B →ₐ[K] k) (σ : (k ≃ₐ[K] k) →* G)
      (v : S →ₐ[k] k) (esc : (B →ₐ[K] k) ≃ (G ⧸ (T j))),
      σ.range ≤ L x ∧ esc y = ((1 : G) : G ⧸ (T j)) ∧
      (∀ ω : k ≃ₐ[K] k, esc ((ω.toAlgHom).comp y) = (σ ω : G) • ((1 : G) : G ⧸ (T j))) ∧
      (∀ r, v (algebraMap R S r) = base x r) ∧
      (∀ i, v (a i) ∈ y.range))))
theorem AffineBettiCharts.toBetti {A : Type} [Group A] {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {pt : X → C} {M : X → Subgroup A}
    {t : Set k} {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    (charts : AffineBettiCharts p I pt M t K)
    :
    BettiCharts p I pt M t K := by
  intro Z hz
  obtain ⟨U,R,ring,dom,cnt,G,compact,D,f,L,base,hd,hc,hs,tr,op,tw⟩ := charts Z hz
  refine ⟨U,R,ring,dom,cnt,G,compact,D,f,L,base,hd,hc,hs,tr,op,?_⟩
  intro T hm ht hf hsur grow

  apply tower_change_output (tw T hm ht hf hsur grow)
  intro j vol h
  obtain ⟨n,S,cr,dom,alg,fin,P,fp,kp,ks,sp,tow,frac,a,W,gen,fg,ne,pl,fib⟩ := h
  obtain ⟨ξ,q,hξ,sur,ker,e⟩ := cover_fiber_coordinates (P := P) K (T j) L base a gen fib
  exact ⟨n,S,cr,dom,alg,fin,P,fp,kp,ξ,W,q,hξ,fg,ne,pl,sur,ker,e⟩
end Q473Plus.Cad
