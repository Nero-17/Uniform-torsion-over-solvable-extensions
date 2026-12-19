import Q473Plus.Lie.GenericTriple
namespace Q473Plus.Lie.Triple
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def slAct (E F H : Module.End K V) (x : Coords K) (v : V) : V :=
  x.1 • E v + x.2.1 • F v + x.2.2 • H v

def slAlt (a : Coords V) (x y : Coords K) : V :=
  (x.2.1*y.2.2 - x.2.2*y.2.1) • a.1 +
  (x.2.2*y.1 - x.1*y.2.2) • a.2.1 +
  (x.1*y.2.1 - x.2.1*y.1) • a.2.2

def slBracket (x y : Coords K) : Coords K :=
  (2*(x.2.2*y.1-x.1*y.2.2), 2*(x.2.1*y.2.2-x.2.2*y.2.1), x.1*y.2.1-x.2.1*y.1)

def slTwoForm (a : Coords V) : Coords K →ₗ[K] Coords K →ₗ[K] V where
  toFun x := {
    toFun := slAlt a x
    map_add' := by intros; simp only [slAlt,Prod.fst_add,Prod.snd_add]; module
    map_smul' := by intros; simp only [slAlt,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]; module }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,slAlt,Prod.fst_add,Prod.snd_add]
    module
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro z
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,slAlt,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]
    module

def slCyclic (E F H : Module.End K V) (ω : Coords K →ₗ[K] Coords K →ₗ[K] V)
    (x y z : Coords K) : V :=
  slAct E F H x (ω y z) - ω (slBracket x y) z

set_option maxHeartbeats 1600000 in
theorem sl_cocycle (E F H : Module.End K V) (a : Coords V)
    (ha : E a.1 + F a.2.1 + H a.2.2 = 0) (x y z : Coords K) :
    slCyclic E F H (slTwoForm a) x y z + slCyclic E F H (slTwoForm a) y z x +
      slCyclic E F H (slTwoForm a) z x y = 0 := by
  let d := x.1*(y.2.1*z.2.2-y.2.2*z.2.1) + x.2.1*(y.2.2*z.1-y.1*z.2.2) +
    x.2.2*(y.1*z.2.1-y.2.1*z.1)
  calc
    _ = d • (E a.1 + F a.2.1 + H a.2.2) := by
      simp only [slCyclic,slAct,slTwoForm,LinearMap.coe_mk,AddHom.coe_mk,slAlt,slBracket,
        map_add,map_smul,d]
      module
    _ = 0 := by rw [ha,smul_zero]
end Q473Plus.Lie.Triple
