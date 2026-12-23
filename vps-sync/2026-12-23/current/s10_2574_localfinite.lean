import Mathlib
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
noncomputable section
namespace Q473.CE74.LocalFinite2574

universe u v w
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section General
variable {C : Type v} [Category.{w} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Forgetting scalars preserves epimorphisms. Use the presheaf coequalizer
and then sheafify, since the section map need not be onto. -/
theorem forget_epi {M N : SheafOfModules.{u} R} (f : M ⟶ N) [Epi f] :
    Epi ((SheafOfModules.toSheaf R).map f) := by
  let L := PresheafOfModules.sheafification.{u} (R := R) (𝟙 R.obj)
  let H := SheafOfModules.forget.{u} R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)
  let P := PresheafOfModules.toPresheaf.{u} R.obj
  let A := SheafOfModules.toSheaf.{u} R
  let B := presheafToSheaf J AddCommGrpCat.{u}
  let adj := PresheafOfModules.sheafificationAdjunction.{u} (R := R) (𝟙 R.obj)
  let φ := H.map f
  haveI hφ : Epi (L.map φ) := by
    have e : L.map φ ≫ adj.counit.app N = adj.counit.app M ≫ f :=
      adj.counit.naturality f
    have h : L.map φ = (adj.counit.app M ≫ f) ≫ inv (adj.counit.app N) := by
      rw [← e, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [h]
    infer_instance
  let q := coequalizer.π φ (0 : H.obj M ⟶ H.obj N)
  have hq : L.map q = 0 := by
    apply (cancel_epi (L.map φ)).mp
    rw [comp_zero, ← L.map_comp, show φ ≫ q = 0 from
      (coequalizer.condition φ 0).trans zero_comp, L.map_zero]
  have hb : B.map (P.map q) = 0 := by
    change A.map (L.map q) = 0
    rw [hq, A.map_zero]
  constructor
  intro D g h eq
  have hh : P.map φ ≫ (g.hom - h.hom) = P.map (0 : H.obj M ⟶ H.obj N) ≫
      (g.hom - h.hom) := by
    rw [P.map_zero, zero_comp, Preadditive.comp_sub, sub_eq_zero]
    exact congrArg (fun z => z.hom) eq
  let co := Cofork.ofπ _ hh
  let hc := isColimitOfHasCoequalizerOfPreservesColimit P φ 0
  have fac : P.map q ≫ hc.desc co = g.hom - h.hom :=
    hc.fac co WalkingParallelPair.one
  have hv : B.map (g.hom - h.hom) = 0 := by rw [← fac, B.map_comp, hb, zero_comp]
  have e : B.map g.hom = B.map h.hom := sub_eq_zero.mp (by rw [← B.map_sub, hv])
  let ad := CategoryTheory.sheafificationAdjunction J AddCommGrpCat.{u}
  apply (cancel_epi (ad.counit.app (A.obj N))).mp
  exact (ad.counit.naturality g).symm.trans
    ((congrArg (fun k => k ≫ ad.counit.app D) e).trans (ad.counit.naturality h))

open SheafOfModules

/-- Evaluate a finite coproduct expression at an arbitrary object. -/
theorem eval_finite {M : SheafOfModules.{u} R} (σ : M.GeneratingSections)
    [Fintype σ.I] (T : Cᵒᵖ) (z : (free (R := R) σ.I).val.obj T) :
    ∃ a : σ.I → R.obj.obj T, ∑ i, a i • (@id (M.val.obj T) ((σ.s i).1 T)) = σ.π.val.app T z := by
  classical
  let F := free (R := R) σ.I
  let ρ : σ.I → (F ⟶ unit R) := fun i =>
    Cofan.IsColimit.desc (isColimitFreeCofan (R := R) σ.I) (fun j => if j = i then 𝟙 (unit R) else (0 : unit R ⟶ unit R))
  have total : (∑ i : σ.I, ρ i ≫ ιFree i ≫ σ.π) = σ.π := by
    refine Cofan.IsColimit.hom_ext (isColimitFreeCofan (R := R) σ.I) _ _ ?_
    intro j
    rw [Preadditive.comp_sum]
    rw [Finset.sum_eq_single j]
    · simp [ρ, ← freeCofan_inj, Category.assoc]
    · intro i _ hij
      simp [ρ, ← freeCofan_inj, Ne.symm hij]
    · simp
  let ev : (F ⟶ M) →+ M.val.obj T :=
    { toFun := fun g => g.val.app T z
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨fun i => (ρ i).val.app T z, ?_⟩
  change _ = ev σ.π
  conv_rhs => rw [← total, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  let g : unit R ⟶ M := ιFree i ≫ σ.π
  have hg : σ.s i = M.unitHomEquiv g :=
    (congrFun (M.freeHomEquiv.apply_symm_apply σ.s) i).symm
  rw [hg]
  let a : R.obj.obj T := (ρ i).val.app T z
  change a • g.val.app T (1 : R.obj.obj T) = g.val.app T a
  have hmul : a • (1 : R.obj.obj T) = (a : R.obj.obj T) := by
    change a * 1 = a
    exact mul_one a
  exact ((g.val.app T).hom.map_smul a (1 : R.obj.obj T)).symm.trans
    (congrArg (fun r : R.obj.obj T => g.val.app T r) hmul)

private theorem finiteLiftCover {M : SheafOfModules.{u} R}
    (σ : M.GeneratingSections) [Fintype σ.I] (Z : C) (b : M.val.obj (op Z)) :
    ∃ S : Sieve Z, S ∈ J Z ∧ ∀ (W : C) (m : W ⟶ Z), S m →
      ∃ c : σ.I → R.obj.obj (op W),
        (∑ k, c k • (@id (M.val.obj (op W)) ((σ.s k).1 (op W)))) =
          M.val.map m.op b := by
  let H := SheafOfModules.toSheaf.{u} R
  haveI he : Epi (H.map σ.π) := forget_epi σ.π
  haveI hl : Sheaf.IsLocallySurjective (H.map σ.π) :=
    (Sheaf.isLocallySurjective_iff_epi' _ (H.map σ.π)).mpr he
  let b' : (H.obj M).obj.obj (op Z) := b
  refine ⟨Presheaf.imageSieve (H.map σ.π).hom (U := Z) b',
    Presheaf.imageSieve_mem J (H.map σ.π).hom (U := op Z) b', ?_⟩
  intro W m hm
  obtain ⟨z, hz⟩ := hm
  obtain ⟨c, hc⟩ := eval_finite σ (op W) z
  exact ⟨c, hc.trans hz⟩

end General

variable {X : Scheme.{u}} (G : X.Modules)

private abbrev underlying : SheafOfModules.{u} X.ringCatSheaf := G

private theorem chooseFrame [SheafOfModules.IsFiniteType (R := X.ringCatSheaf) G]
    (x : X) : ∃ U : X.Opens, x ∈ U ∧
      ∃ σ : ((underlying G).over U).GeneratingSections, Finite σ.I := by
  obtain ⟨p, pf⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData (underlying G)
  obtain ⟨L, f, hL, hx⟩ := p.coversTop (⊤ : X.Opens) x (by trivial)
  obtain ⟨i, ⟨g⟩⟩ := (Sieve.mem_ofObjects_iff ..).mp hL
  exact ⟨p.X i, g.le hx, p.generators i, (pf.isFiniteType i).finite⟩

private def frame {U : X.Opens}
    (σ : ((underlying G).over U).GeneratingSections) (k : σ.I) : Γ(G,U) :=
  (σ.s k).1 (op (Over.mk (𝟙 U)))

private theorem reindexFrame {U : X.Opens}
    (σ : ((underlying G).over U).GeneratingSections) [Fintype σ.I]
    {n : ℕ} (e : Fin n ≃ σ.I) (W : Over U) (c : σ.I → Γ(X,W.left)) :
    (∑ k, c (e k) • G.presheaf.map W.hom.op (frame G σ (e k))) =
      ∑ k, c k • G.presheaf.map W.hom.op (frame G σ k) := by
  exact Equiv.sum_comp e (fun k => c k • G.presheaf.map W.hom.op (frame G σ k))

private theorem liftOnFrame {U : X.Opens}
    (σ : ((underlying G).over U).GeneratingSections) [Fintype σ.I]
    (Z : Over U) (y : X) (hy : y ∈ Z.left) (a : Γ(G,Z.left)) :
    ∃ W : Over U, ∃ m : W ⟶ Z, y ∈ W.left ∧ ∃ c : σ.I → Γ(X,W.left),
      (∑ k, c k • G.presheaf.map W.hom.op (frame G σ k)) =
        G.presheaf.map m.left.op a := by
  obtain ⟨S, hc, hS⟩ := finiteLiftCover σ Z a
  rw [GrothendieckTopology.mem_over_iff] at hc
  obtain ⟨B, l, ⟨W, m, n, hm, _⟩, hb⟩ := hc y hy
  obtain ⟨c, hsum⟩ := hS W m hm
  let coeff : σ.I → Γ(X,W.left) := c
  refine ⟨W, m, n.le hb, c, ?_⟩
  let T : Over U := Over.mk (𝟙 U)
  have ev (k : σ.I) : G.presheaf.map W.hom.op (frame G σ k) =
      (@id (((underlying G).over U).val.obj (op W)) ((σ.s k).1 (op W))) :=
    PresheafOfModules.sections_property (σ.s k)
      (Over.homMk W.hom (by simp [T]) : W ⟶ T).op
  exact (Finset.sum_congr rfl (fun k _ =>
    congrArg (fun z : Γ(G,W.left) => coeff k • z) (ev k))).trans hsum

/-- The germ formulation used by Support2574, with V chosen before the
representative and the family fixed before V. -/
theorem localFinite [SheafOfModules.IsFiniteType (R := X.ringCatSheaf) G] :
    ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ n : ℕ, ∃ s : Fin n → Γ(G,U),
    ∀ (V : X.Opens), V ≤ U → ∀ (y : X), y ∈ V →
      ∀ t : G.presheaf.stalk y, ∃ W : X.Opens, ∃ hy : y ∈ W, ∃ i : W ⟶ V,
        ∃ j : W ⟶ U, ∃ a : Fin n → Γ(X,W),
          G.presheaf.germ W y hy (∑ k, a k • G.presheaf.map j.op (s k)) = t := by
  classical
  intro x
  obtain ⟨U, hU, σ, hfin⟩ := chooseFrame G x
  letI : Fintype σ.I := Fintype.ofFinite _
  let e : Fin (Fintype.card σ.I) ≃ σ.I := (Fintype.equivFin σ.I).symm
  refine ⟨U, hU, Fintype.card σ.I, fun k => frame G σ (e k), ?_⟩
  intro V hV y hyv t
  obtain ⟨A, hA, hy, a, ha⟩ := G.presheaf.exists_le_germ_eq t hyv
  let Z : Over U := Over.mk (homOfLE (hA.trans hV))
  obtain ⟨W, m, hw, c, hc⟩ := liftOnFrame G σ Z y hy a
  refine ⟨W.left, hw, m.left ≫ homOfLE hA, W.hom, fun k => c (e k), ?_⟩
  rw [reindexFrame G σ e W c, hc]
  exact (G.presheaf.germ_res_apply m.left y hw a).trans ha

end Q473.CE74.LocalFinite2574
