import Q473Plus.Effect.ConeDegree
namespace Q473Plus.Effect.Atlas.Query
variable {k : Type} [Field k] {r : ℕ}
abbrev TripleIndex (r : ℕ) := Fin r × Fin r × Fin r

def segrePoint (x y z : Fin r → k) (i : TripleIndex r) := x i.1 * y i.2.1 * z i.2.2

noncomputable def segreFirst (f : (Fin r → k) ≃ₗ[k] (Fin r → k)) :
    (TripleIndex r → k) ≃ₗ[k] (TripleIndex r → k) where
  toFun := fun u i => f (fun a => u (a,i.2.1,i.2.2)) i.1
  invFun := fun u i => f.symm (fun a => u (a,i.2.1,i.2.2)) i.1
  left_inv := by intro u; funext i; exact congrFun (f.symm_apply_apply (fun a => u (a,i.2.1,i.2.2))) i.1
  right_inv := by intro u; funext i; exact congrFun (f.apply_symm_apply (fun a => u (a,i.2.1,i.2.2))) i.1
  map_add' := by
    intro u v; funext i
    exact congrFun (map_add f (fun a => u (a,i.2.1,i.2.2)) (fun a => v (a,i.2.1,i.2.2))) i.1
  map_smul' := by
    intro c u; funext i
    exact congrFun (map_smul f c (fun a => u (a,i.2.1,i.2.2))) i.1

theorem segreFirst_point (f : (Fin r → k) ≃ₗ[k] (Fin r → k)) (x y z : Fin r → k) :
    segreFirst f (segrePoint x y z) = segrePoint (f x) y z := by
  funext i
  change f (fun a => segrePoint x y z (a,i.2.1,i.2.2)) i.1 = _
  have h : (fun a => segrePoint x y z (a,i.2.1,i.2.2)) = (y i.2.1 * z i.2.2) • x := by
    ext; simp [segrePoint] <;> ring
  rw [h,map_smul]
  simp only [Pi.smul_apply,smul_eq_mul,segrePoint]
  ring

noncomputable def segreSecond (f : (Fin r → k) ≃ₗ[k] (Fin r → k)) :
    (TripleIndex r → k) ≃ₗ[k] (TripleIndex r → k) where
  toFun := fun u i => f (fun a => u (i.1,a,i.2.2)) i.2.1
  invFun := fun u i => f.symm (fun a => u (i.1,a,i.2.2)) i.2.1
  left_inv := by intro u; funext i; exact congrFun (f.symm_apply_apply (fun a => u (i.1,a,i.2.2))) i.2.1
  right_inv := by intro u; funext i; exact congrFun (f.apply_symm_apply (fun a => u (i.1,a,i.2.2))) i.2.1
  map_add' := by
    intro u v; funext i
    exact congrFun (map_add f (fun a => u (i.1,a,i.2.2)) (fun a => v (i.1,a,i.2.2))) i.2.1
  map_smul' := by
    intro c u; funext i
    exact congrFun (map_smul f c (fun a => u (i.1,a,i.2.2))) i.2.1

theorem segreSecond_point (f : (Fin r → k) ≃ₗ[k] (Fin r → k)) (x y z : Fin r → k) :
    segreSecond f (segrePoint x y z) = segrePoint x (f y) z := by
  funext i
  change f (fun a => segrePoint x y z (i.1,a,i.2.2)) i.2.1 = _
  have h : (fun a => segrePoint x y z (i.1,a,i.2.2)) = (x i.1 * z i.2.2) • y := by
    ext; simp [segrePoint] <;> ring
  rw [h,map_smul]
  simp only [Pi.smul_apply,smul_eq_mul,segrePoint]
  ring

noncomputable def segreThird (f : (Fin r → k) ≃ₗ[k] (Fin r → k)) :
    (TripleIndex r → k) ≃ₗ[k] (TripleIndex r → k) where
  toFun := fun u i => f (fun a => u (i.1,i.2.1,a)) i.2.2
  invFun := fun u i => f.symm (fun a => u (i.1,i.2.1,a)) i.2.2
  left_inv := by intro u; funext i; exact congrFun (f.symm_apply_apply (fun a => u (i.1,i.2.1,a))) i.2.2
  right_inv := by intro u; funext i; exact congrFun (f.apply_symm_apply (fun a => u (i.1,i.2.1,a))) i.2.2
  map_add' := by
    intro u v; funext i
    exact congrFun (map_add f (fun a => u (i.1,i.2.1,a)) (fun a => v (i.1,i.2.1,a))) i.2.2
  map_smul' := by
    intro c u; funext i
    exact congrFun (map_smul f c (fun a => u (i.1,i.2.1,a))) i.2.2

theorem segreThird_point (f : (Fin r → k) ≃ₗ[k] (Fin r → k)) (x y z : Fin r → k) :
    segreThird f (segrePoint x y z) = segrePoint x y (f z) := by
  funext i
  change f (fun a => segrePoint x y z (i.1,i.2.1,a)) i.2.2 = _
  have h : (fun a => segrePoint x y z (i.1,i.2.1,a)) = (x i.1 * y i.2.1) • z := by
    ext; simp [segrePoint] <;> ring
  rw [h,map_smul]
  simp only [Pi.smul_apply,smul_eq_mul,segrePoint]

noncomputable def segreFrame (f : (Fin r → k) ≃ₗ[k] (Fin r → k)) :=
  ((segreFirst f).trans (segreSecond f)).trans (segreThird f)

theorem segreFrame_point (f : (Fin r → k) ≃ₗ[k] (Fin r → k)) (x y z : Fin r → k) :
    segreFrame f (segrePoint x y z) = segrePoint (f x) (f y) (f z) := by
  simp only [segreFrame,LinearEquiv.trans_apply,segreFirst_point,segreSecond_point,segreThird_point]
end Q473Plus.Effect.Atlas.Query
