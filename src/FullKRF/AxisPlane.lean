import FullKRF.AxisRows

/-! # Graph construction from an annihilated plane projecting onto the real tangent space -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
namespace AncientKRF.Paper.Isotropic
namespace ComplexStructure
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V → V → V → V → ℝ} {P Q : Module.End ℝ V} {a b : V} {r : ℝ}

abbrev Four := Fin 4 → ℝ
variable {u v w : V × V}

/-- The underlying real four-plane of a complex two-plane. -/
def plane (u v : V × V) : Four →ₗ[ℝ] V × V where
  toFun z := z 0 • u + z 1 • rot u + z 2 • v + z 3 • rot v
  map_add' a b := by simp only [Pi.add_apply,add_smul]; abel
  map_smul' r z := by simp only [Pi.smul_apply,smul_eq_mul,smul_add,smul_smul,RingHom.id_apply]

theorem rot_mem (u v : V × V) (z : Four) :
    rot (plane u v z) ∈ LinearMap.range (plane u v) := by
  refine ⟨![-z 1,z 0,-z 3,z 2],?_⟩
  ext <;> simp [plane,rot] <;> abel

theorem Paired.plane_left (hu : Paired T u w) (hv : Paired T v w) (h : IsAlgCurvForm T)
    (z : Four) : Paired T (plane u v z) w :=
  (((hu.smul h (z 0)).add ((hu.rotate h).smul h (z 1)) h).add
    (hv.smul h (z 2)) h).add ((hv.rotate h).smul h (z 3)) h

theorem Paired.plane_both (hu : Paired T u v) (h : IsAlgCurvForm T)
    (z y : Four) : Paired T (plane u v z) (plane u v y) :=
  (((paired_self h u).plane_left (hu.swap h) h y).swap h).plane_left
    ((hu.plane_left (paired_self h v) h y).swap h) h z

def realPart (u v : V × V) : Four →ₗ[ℝ] V :=
  (LinearMap.fst ℝ V V).comp (plane u v)

theorem Paired.graph [FiniteDimensional ℝ V] (hu : Paired T u v)
    (h : IsAlgCurvForm T) (hd : Module.finrank ℝ V = 4)
    (hi : Function.Injective (realPart u v)) :
    ∃ P : Module.End ℝ V, Squares P ∧ Compatible T P := by
  have he : Module.finrank ℝ Four = Module.finrank ℝ V := by simp [Four,hd]
  have hon := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi
  let E := LinearEquiv.ofBijective (realPart u v) ⟨hi,hon⟩
  let P := (LinearMap.snd ℝ V V).comp ((plane u v).comp E.symm.toLinearMap)
  have hh (a : V) : plane u v (E.symm a) = (a,P a) :=
    Prod.ext (E.apply_symm_apply a) rfl
  have hP (a b : V) (hm : (a,b) ∈ LinearMap.range (plane u v)) : P a = b := by
    obtain ⟨z,hz⟩ := hm
    have ha : E z = a := congrArg Prod.fst hz
    have hk := congrArg Prod.snd (hh (E z))
    rw [E.symm_apply_apply,hz,ha] at hk
    exact hk.symm
  refine ⟨P,?_,?_⟩
  · intro a
    have hm := rot_mem u v (E.symm a)
    rw [hh] at hm
    have hs := hP (-P a) a hm
    rwa [map_neg,neg_eq_iff_eq_neg] at hs
  intro a b p q
  have hk := hu.plane_both h (E.symm a) (E.symm b)
  rw [hh,hh] at hk
  exact neg_eq_iff_eq_neg.mp (hk p q).2.symm

end ComplexStructure
end AncientKRF.Paper.Isotropic
end
