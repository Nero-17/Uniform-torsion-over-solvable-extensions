import s10_2557_twist_cover

open AlgebraicGeometry CategoryTheory
namespace Q473.CE74.Frames
noncomputable section
universe u
variable {B : Scheme.{u}} {M N F : B.Modules} {U V W : B.Opens}

theorem transition_restrict (s t : Frame M U) (h : V ≤ U) :
    (B.presheaf.map (homOfLE h).op).hom (transition s t : Γ(B,U)) =
      (transition (s.restrict h) (t.restrict h) : Γ(B,V)) := by
  apply (t.basis V h).injective
  have he := congrArg (fun z => M.presheaf.map (homOfLE h).op z) (transition_spec s t)
  rw [t.natural le_rfl h, s.natural le_rfl h] at he
  have hone : B.presheaf.map (homOfLE h).op 1 = 1 :=
    map_one (B.presheaf.map (homOfLE h).op).hom
  rw [hone] at he
  exact he.trans (transition_spec (s.restrict h) (t.restrict h)).symm

theorem transition_chain (s t r : Frame M U) :
    transition s t * transition t r = transition s r := by
  apply Units.ext
  apply (r.basis U le_rfl).injective
  rw [Units.val_mul, ← smul_eq_mul, map_smul, transition_spec, transition_spec]
  rw [← map_smul, smul_eq_mul, mul_one, transition_spec]

def compareUnit (e : M ≅ N) (s : Frame M U) (t : Frame N U) :=
  transition (s.transport e) t

theorem overlap_power (e : M ≅ N) (s : Frame M U) (t : Frame M V)
    (s' : Frame N U) (t' : Frame N V) (p : Frame F U) (q : Frame F V)
    (l : W ≤ U) (r : W ≤ V) (j : ℕ) (x : Γ(B,U)) (y : Γ(B,V)) :
    let L := (B.presheaf.map (homOfLE l).op).hom
    let R := (B.presheaf.map (homOfLE r).op).hom
    let f := (transition (q.restrict r) (p.restrict l) : Γ(B,W))
    let d := (transition (t.restrict r) (s.restrict l) : Γ(B,W))
    let b := (transition (t'.restrict r) (s'.restrict l) : Γ(B,W))
    L x = f * d ^ j * R y ↔
      L ((compareUnit e s s' : Γ(B,U)) ^ j * x) =
        f * b ^ j * R ((compareUnit e t t' : Γ(B,V)) ^ j * y) := by
  intro L R f d b
  let a := transition ((s.restrict l).transport e) (s'.restrict l)
  let c := transition ((t.restrict r).transport e) (t'.restrict r)
  have ha : L (compareUnit e s s' : Γ(B,U)) = (a : Γ(B,W)) :=
    transition_restrict (s.transport e) s' l
  have hc : R (compareUnit e t t' : Γ(B,V)) = (c : Γ(B,W)) :=
    transition_restrict (t.transport e) t' r
  have hcomm : d * (a : Γ(B,W)) = (c : Γ(B,W)) * b := by
    change (transition (t.restrict r) (s.restrict l) : Γ(B,W)) * _ = _
    rw [← transition_transport (t.restrict r) (s.restrict l) e]
    exact congrArg Units.val ((transition_chain ((t.restrict r).transport e)
      ((s.restrict l).transport e) (s'.restrict l)).trans
      (transition_chain ((t.restrict r).transport e) (t'.restrict r) (s'.restrict l)).symm)
  rw [map_mul L, map_pow L, ha, map_mul R, map_pow R, hc]
  have hh : (a : Γ(B,W)) ^ j * (f * d ^ j * R y) =
      f * b ^ j * ((c : Γ(B,W)) ^ j * R y) := by
    calc
      _ = f * (d * (a : Γ(B,W))) ^ j * R y := by rw [mul_pow]; ring
      _ = _ := by rw [hcomm, mul_pow]; ring
  rw [← hh]
  exact ((a.isUnit.pow j).mul_right_inj).symm

theorem comparison_restriction (e : M ≅ N) (s : Frame M U) (t : Frame N U)
    (h : V ≤ U) (j : ℕ) (x : Γ(B,U)) :
    let L := (B.presheaf.map (homOfLE h).op).hom
    L ((compareUnit e s t : Γ(B,U)) ^ j * x) =
      (compareUnit e (s.restrict h) (t.restrict h) : Γ(B,V)) ^ j * L x := by
  intro L
  rw [map_mul, map_pow]
  exact congrArg (fun z : Γ(B,V) => z ^ j * L x) (transition_restrict (s.transport e) t h)

@[simp] theorem comparison_zero (e : M ≅ N) (s : Frame M U) (t : Frame N U)
    (x : Γ(B,U)) : (compareUnit e s t : Γ(B,U)) ^ 0 * x = x := by simp
end
end Q473.CE74.Frames
#print axioms Q473.CE74.Frames.overlap_power