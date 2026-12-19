import Q473Plus.Effect.TransitionRule
import Q473Plus.Effect.FrameUnique
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
namespace Compare
variable {X : Scheme.{0}} {J : Type} {U : J → X.Opens} {a : Transitions U}
def res (M : X.Modules) {V W : X.Opens} (g : W ≤ V) (s : Γ(M,V)) : Γ(M,W) :=
  M.presheaf.map (homOfLE g).op s
theorem comp (M : X.Modules) {V W T : X.Opens} (g : W ≤ V) (h : T ≤ W) (s : Γ(M,V)) :
    res M h (res M g s) = res M (h.trans g) s := by
  unfold res
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl
structure Based (a : Transitions U) where
  M : X.Modules
  f : ∀ i, SheafOfModules.over M (U i) ≅ SheafOfModules.unit _
  rule : ∀ i j, res M (inf_le_left : U i ⊓ U j ≤ U i) (frameOfIso M (U i) (f i)) =
    a.val i j • res M (inf_le_right : U i ⊓ U j ≤ U j) (frameOfIso M (U j) (f j))
namespace Based
variable (P Q : Based a)
def basis (i : J) {V : X.Opens} (g : V ≤ U i) := res P.M g (frameOfIso P.M (U i) (P.f i))
def coeff (i : J) {V W : X.Opens} (g : W ≤ U i) (h : W ≤ V) (s : Γ(P.M,V)) :=
  (iso_local_frame P.M (U i) (P.f i) W g (res P.M h s)).choose
theorem spec (i : J) {V W : X.Opens} (g : W ≤ U i) (h : W ≤ V) (s : Γ(P.M,V)) :
    P.coeff i g h s • P.basis i g = res P.M h s :=
  (iso_local_frame P.M (U i) (P.f i) W g (res P.M h s)).choose_spec
theorem rs (M : X.Modules) {V W : X.Opens} (g : W ≤ V) (r : Γ(X,V)) (s : Γ(M,V)) :
    res M g (r • s) = X.presheaf.map (homOfLE g).op r • res M g s :=
  (underlyingModule M).map_smul (homOfLE g).op r s
theorem bc (i : J) {V W : X.Opens} (g : W ≤ V) (h : V ≤ U i) :
    res P.M g (P.basis i h) = P.basis i (g.trans h) := comp _ _ _ _
theorem cc (i : J) {V W T : X.Opens} (g : W ≤ U i) (h : W ≤ V) (k : T ≤ W) (s : Γ(P.M,V)) :
    X.presheaf.map (homOfLE k).op (P.coeff i g h s) = P.coeff i (k.trans g) (k.trans h) s := by
  apply frame_unique P.M _ (P.f i) (k.trans g)
  have e := congrArg (res P.M k) (P.spec i g h s)
  rw [rs,bc,comp] at e
  exact e.trans (P.spec i _ _ s).symm
theorem switch (i j : J) {W : X.Opens} (g : W ≤ U i) (h : W ≤ U j) :
    P.basis i g = X.presheaf.map (homOfLE (le_inf g h)).op (a.val i j) • P.basis j h := by
  have e := congrArg (res P.M (le_inf g h)) (P.rule i j)
  rw [rs,comp,comp] at e
  exact e
theorem same (i j : J) {V W : X.Opens} (g : W ≤ U i) (h : W ≤ U j) (k : W ≤ V) (s : Γ(P.M,V)) :
    P.coeff i g k s • Q.basis i g = P.coeff j h k s • Q.basis j h := by
  have e := (P.spec i g k s).trans (P.spec j h k s).symm
  rw [P.switch i j g h,smul_smul] at e
  rw [Q.switch i j g h,smul_smul,frame_unique P.M _ (P.f j) h _ _ e]
theorem cov (cover : iSup U = ⊤) (V : X.Opens) : V ≤ ⨆ i, V ⊓ U i := by
  rw [← inf_iSup_eq, cover, inf_top_eq]
theorem glue (cover : iSup U = ⊤) {V : X.Opens} (s : Γ(P.M,V)) :
    ∃ t : Γ(Q.M,V), ∀ i, res Q.M (inf_le_left : V ⊓ U i ≤ V) t =
      P.coeff i inf_le_right inf_le_left s • Q.basis i inf_le_right := by
  apply (TopCat.Sheaf.existsUnique_gluing' ⟨_,Q.M.isSheaf⟩ (fun i => V ⊓ U i) V
    (fun _ => homOfLE inf_le_left) (cov cover V)
    (fun i => P.coeff i (inf_le_right : V ⊓ U i ≤ U i) inf_le_left s • Q.basis i inf_le_right) ?_).exists
  intro i j
  change res Q.M (inf_le_left : (V ⊓ U i) ⊓ (V ⊓ U j) ≤ _) (_ • _) =
    res Q.M inf_le_right (_ • _)
  rw [rs,rs,bc,bc,cc,cc]
  exact P.same Q i j _ _ _ s
variable (cover : iSup U = ⊤)
def move (cover : iSup U = ⊤) {V : X.Opens} (s : Γ(P.M,V)) := (P.glue Q cover s).choose
include cover in
theorem law {V W : X.Opens} (i : J) (g : W ≤ U i) (h : W ≤ V) (s : Γ(P.M,V)) :
    res Q.M h (P.move Q cover s) = P.coeff i g h s • Q.basis i g := by
  have e := congrArg (res Q.M (le_inf h g)) ((P.glue Q cover s).choose_spec i)
  rw [comp,rs,bc,cc] at e
  exact e
include cover in
theorem extn {V : X.Opens} (s t : Γ(P.M,V))
    (e : ∀ i, res P.M (inf_le_left : V ⊓ U i ≤ V) s = res P.M inf_le_left t) : s = t :=
  TopCat.Sheaf.eq_of_locally_eq' ⟨_,P.M.isSheaf⟩ (fun i => V ⊓ U i) V
    (fun _ => homOfLE inf_le_left) (cov cover V) s t e
include cover in
theorem carry {V W : X.Opens} (i : J) (g : W ≤ U i) (h : W ≤ V) (s : Γ(P.M,V))
    (r : Γ(X,W)) (e : r • P.basis i g = res P.M h s) :
    res Q.M h (P.move Q cover s) = r • Q.basis i g := by
  rw [P.law Q cover i g h,frame_unique P.M _ (P.f i) g _ _ ((P.spec i g h s).trans e.symm)]
include cover in
theorem back {V : X.Opens} (s : Γ(P.M,V)) : Q.move P cover (P.move Q cover s) = s := by
  apply P.extn cover
  intro i
  exact (Q.carry P cover i inf_le_right inf_le_left _ _
    (P.law Q cover i inf_le_right inf_le_left s).symm).trans (P.spec i _ _ s)
theorem ra (M : X.Modules) {V W : X.Opens} (h : W ≤ V) (s t : Γ(M,V)) :
    res M h (s+t) = res M h s + res M h t := map_add _ _ _
include cover in
theorem plus {V : X.Opens} (s t : Γ(P.M,V)) :
    P.move Q cover (s+t) = P.move Q cover s + P.move Q cover t := by
  apply Q.extn cover
  intro i
  rw [ra,P.law Q cover i inf_le_right inf_le_left s,P.law Q cover i inf_le_right inf_le_left t,← add_smul]
  apply P.carry Q cover
  rw [add_smul,ra,spec,spec]
include cover in
theorem scale {V : X.Opens} (r : Γ(X,V)) (s : Γ(P.M,V)) :
    P.move Q cover (r • s) = r • P.move Q cover s := by
  apply Q.extn cover
  intro i
  rw [rs,P.law Q cover i inf_le_right inf_le_left s,smul_smul]
  apply P.carry Q cover
  rw [← smul_smul,rs,spec]
include cover in
theorem nat {V W : X.Opens} (h : W ≤ V) (s : Γ(P.M,V)) :
    P.move Q cover (res P.M h s) = res Q.M h (P.move Q cover s) := by
  apply Q.extn cover
  intro i
  rw [comp,P.law Q cover i inf_le_right _ s]
  apply P.carry Q cover
  rw [comp,spec]
def arrow (cover : iSup U = ⊤) : P.M ⟶ Q.M where
  val := PresheafOfModules.homMk {
    app := fun V => AddCommGrpCat.ofHom (show Γ(P.M,V.unop) →+ Γ(Q.M,V.unop) from
      AddMonoidHom.mk' (P.move Q cover) (P.plus Q cover))
    naturality := by
      intro V W f
      ext s
      exact P.nat Q cover f.unop.le s
  } (by intro V r s; exact P.scale Q cover r s)
def iso (cover : iSup U = ⊤) : P.M ≅ Q.M where
  hom := P.arrow Q cover
  inv := Q.arrow P cover
  hom_inv_id := by
    apply Scheme.Modules.hom_ext
    intro V
    ext s
    exact P.back Q cover s
  inv_hom_id := by
    apply Scheme.Modules.hom_ext
    intro V
    ext s
    exact Q.back P cover s
end Based
end Compare
theorem transition_comparison {X : Scheme.{0}} {J : Type} {U : J → X.Opens}
    (a : Transitions U) (cover : (⨆ i, U i) = ⊤) (M : X.Modules)
    (f : ∀ i, SheafOfModules.over M (U i) ≅ SheafOfModules.unit _)
    (rule : ∀ i j, M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op
      (frameOfIso M (U i) (f i)) = a.val i j • M.presheaf.map
      (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (frameOfIso M (U j) (f j))) :
    Nonempty (a.line ≅ M) :=
  ⟨Compare.Based.iso (a := a) ⟨a.line,a.triv,a.frame_rule⟩ ⟨M,f,rule⟩ cover⟩
end
end Q473Plus.Effect.Payload

