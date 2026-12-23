import KRFRank.Holomorphic
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling

/-! # The static curvature identity at an Einstein metric via homothetic flow -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 500000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open Filter Set DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open scoped Topology
variable {l : ℝ}

def Einstein (g : SmoothRiemannianMetric I M) (l : ℝ) : Prop :=
  ∀ y : M, ∀ a b, ricciTensor g y a b = l * g.inner y a b

private def factor (l t : ℝ) := max (1/2) (1-2*l*t)

private theorem factor_pos (l t : ℝ) : 0 < factor l t :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ _)

private theorem factor_eq (hl : 0 < l) {t : ℝ} (ht : t ≤ 1/(4*l)) :
    factor l t = 1 - 2*l*t := by
  have he := (le_div_iff₀ (by positivity : 0 < 4*l)).mp ht
  exact max_eq_right (by linarith only [he])

private def homothety (g : SmoothRiemannianMetric I M) (l : ℝ) : SolutionFamily (I := I) (M := M) :=
  ⟨fun t => scaleMetric _ (factor_pos l t) g⟩

omit [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem homothety_smooth (g : SmoothRiemannianMetric I M) (hl : 0 < l) :
    JointSmooth (homothety g l) (Iic (1/(4*l))) := by
  have hs : ContMDiff (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞ (fun p : ℝ × M => 1 - 2*l*p.1) :=
    contMDiff_const.sub (contMDiff_const.mul contMDiff_fst)
  have hm := hs.smul_bundle (g.contMDiff.comp (contMDiff_snd (I := 𝓘(ℝ,ℝ))))
  apply hm.contMDiffOn.congr
  intro p hp
  change (⟨p.2, factor l p.1 • g.inner p.2⟩ :
    TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) = _
  rw [factor_eq hl hp.1]

private theorem Einstein.solution (he : Einstein g l) (hl : 0 < l) :
    IsSolutionOn (homothety g l) (RealTimeInterval.infiniteClosed (1/(4*l)) 0 (by positivity)) := by
  refine isSolutionOn_of_joint_metric (RealTimeInterval.infiniteClosed (1/(4*l)) 0 (by positivity))
    (uniqueDiffOn_Iic (1/(4*l))) (homothety g l).metric (homothety_smooth g hl) ?_
  intro t ht y a b
  change HasDerivWithinAt (fun s => factor l s * g.inner y a b)
    (-2 * ricciTensor (scaleMetric _ (factor_pos l t) g) y a b) (Iic (1/(4*l))) t
  rw [ricciTensor_scaleMetric,he y]
  have hd := ((((hasDerivAt_id' t).const_mul (2*l)).const_sub 1).mul_const
    (g.inner y a b)).hasDerivWithinAt (s := Iic (1/(4*l)))
  have hh : t ≤ 1/(4*l) := le_of_lt ht
  have hv : -(2*l*1)*g.inner y a b = -2*(l*g.inner y a b) := by ring
  rw [hv] at hd
  exact hd.congr (fun s hs => by rw [factor_eq hl hs]) (by rw [factor_eq hl hh])

theorem Einstein.static (he : Einstein g l) (hl : 0 < l) (x : M) (z : Fin 4 → TangentSpace I x) :
    roughLap0SField g (metricRm04 g) x z -
      2 * curvatureQuadraticCombination g (metricRm04 g) x z - ricciDrift g x z =
      -2*l * metricRm04 g x z := by
  have hp : 0 < 1/(4*l) := by positivity
  have hd : HasDerivAt (fun t => metricRm04 ((homothety g l).metric t) x z)
      (-2*l * metricRm04 g x z) 0 := by
    have h := ((((hasDerivAt_id' (0:ℝ)).const_mul (2*l)).const_sub 1).mul_const
      (metricRm04 g x z))
    refine (h.congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [Iic_mem_nhds hp] with t ht
    change metricRm04 (scaleMetric _ (factor_pos l t) g) x z = _
    rw [metricRm_scale]
    change factor l t * _ = _
    rw [factor_eq hl ht]
    rfl
  have hi : (homothety g l).metric 0 = g := by
    change scaleMetric _ (factor_pos l 0) g = g
    have ht : factor l 0 = 1 := by rw [factor_eq hl hp.le]; ring
    simp only [ht,scaleMetric_one_eq]
  have eq := (riemann_hasDerivAt_of_solution (homothety g l) (he.solution hl) ⟨0,hp⟩ x z).unique hd
  let q := (homothety g l).metric 0
  change roughLap0SField q (metricRm04 q) x z -
    2 * curvatureQuadraticCombination q (metricRm04 q) x z - ricciDrift q x z =
      -2*l * metricRm04 g x z at eq
  unfold q at eq
  rw [hi] at eq
  exact eq

end AncientKRF.TwoPlanes
end
