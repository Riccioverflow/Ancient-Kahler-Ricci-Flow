import KRFSphere.DbarSolve

/-! # Nonnegative twists, including the tangent and normal transitions -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {f : ℂ → F}

variable {m : ℂ → ℂ} {g : ℂ → F}

def twist (k : ℕ) (z : ℂ) : ℂ := (z / 2)^k

def tangent (z : ℂ) : ℂ := -(z^2/4)

theorem twist_weight (k : ℕ) : Weight (twist k) := by
  refine ⟨by unfold twist; fun_prop,fun z hz => ?_⟩
  rw [twist,twist,← mul_pow,invChart,show z/2*(4/z/2) = 1 by field_simp; norm_num,one_pow]

theorem tangent_weight : Weight tangent := by
  refine ⟨by unfold tangent; fun_prop,fun z hz => ?_⟩
  unfold tangent invChart
  field_simp

theorem normal_weight : Weight (fun _ => 1) :=
  ⟨differentiable_const _,fun _ _ => one_mul _⟩

/-- This is the change of vector component, inverse to the change of frame
given by the derivative of z = 4/w. -/
theorem tangent_chart {w : ℂ} (hw : w ≠ 0) :
    deriv invChart w * tangent w = 1 := by
  rw [(invChart_hasDeriv hw).deriv,tangent]
  field_simp

/-- One prescribed value can also be imposed in the first chart. -/
theorem sphere_solve_at (hm : Weight m) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : Matches (formWeight m) f g) (z : ℂ) (a : F) :
    ∃ u v : ℂ → F, ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧ Matches m u v ∧
      dbar u = f ∧ dbar v = g ∧ u z = a := by
  obtain ⟨u,v,hu,hv,he,hf',hg'⟩ := sphere_solve hm hf hg h
  let b : ℂ → F := fun _ => a - u z
  let c : ℂ → F := m • b
  have hb : Differentiable ℂ b := differentiable_const _
  have hc : Differentiable ℂ c := hm.hol.smul hb
  have hb' : ContDiff ℝ ∞ b := contDiff_const
  have hc' : ContDiff ℝ ∞ c := (hc.contDiff (n := ∞)).restrict_scalars ℝ
  have hbc : Matches m b c := fun _ _ => rfl
  refine ⟨u+b,v+c,hu.add hb',hv.add hc',he.add hbc,?_,?_,?_⟩
  · funext w
    have hd := (hb w).restrictScalars ℝ
    rw [dbar_add (hu.differentiable (by decide) w) hd,hf',(complex_iff hd).mp (hb w),add_zero]
  · funext w
    have hd := (hc w).restrictScalars ℝ
    rw [dbar_add (hv.differentiable (by decide) w) hd,hg',(complex_iff hd).mp (hc w),add_zero]
  change u z + (a - u z) = a
  abel

theorem nonnegative_twist (k : ℕ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : Matches (formWeight (twist k)) f g) :
    ∃ u v : ℂ → F, ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧ Matches (twist k) u v ∧
      dbar u = f ∧ dbar v = g ∧ u 0 = 0 :=
  sphere_solve_at (twist_weight k) hf hg h 0 0

end AncientKRF.Sphere.Dolbeault
end
