import KRFRank.RicciComponents
import KRFRank.Gauge

/-! # Differentiating the squared Ricci norm in a moving orthonormal frame -/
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

set_option maxHeartbeats 1000000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Family
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open Set Filter
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f : Module.Basis ι ℝ (TangentSpace I x)} {r : ι → ℝ}

variable [SigmaCompactSpace M] {F : AncientFlow I M} {t : ℝ}

theorem ricci_norm_deriv_frame (ht : t < 0) (hk : IsKahler (F.S.metric t) J)
    (hb : BKAt (F.S.metric t) J x)
    (hf : ∀ i j, (F.S.metric t).inner x (f i) (f j) = if i = j then 1 else 0)
    (hr : ∀ i j, ricciTensor (F.S.metric t) x (f i) (f j) = if i = j then r i else 0) :
    HasDerivAt (fun s => ricciNorm F.S s x)
      (∑ i, 2 * r i * (lapRic F.S t x (f i) (f i) +
        2 * curvatureRicciContractionAt (F.S.metric t) x (vec2 (f i) (f i)))) t := by
  obtain ⟨G⟩ := F.past_gauge
  let v (i : ι) (s : ℝ) := G.U s x ((G.U t x).symm (f i))
  have hv (i) : v i t = f i := (G.U t x).apply_symm_apply _
  have hnorm (s : ℝ) (hs : s ≤ 0) : ricciNorm F.S s x =
      ∑ i, ∑ j, ricciTensor (F.S.metric s) x (v i s) (v j s) ^ 2 := by
    let b := f.map ((G.U t x).symm.trans (G.U s x)).toLinearEquiv
    have horth (i j : ι) : (F.S.metric s).inner x (b i) (b j) = if i = j then 1 else 0 := by
      change (F.S.metric s).inner x (v i s) (v j s) = _
      rw [← hf,← hv,← hv]
      unfold v
      rw [G.iso s hs,G.iso t ht.le]
    exact ricci_components (f := b) horth
  let Q (i j : ι) := lapRic F.S t x (f i) (f j) +
    2 * curvatureRicciContractionAt (F.S.metric t) x (vec2 (f i) (f j))
  let R (i j : ι) (s : ℝ) := ricciTensor (F.S.metric s) x (v i s) (v j s)
  have hd (i j : ι) : HasDerivAt (fun s => R i j s ^ 2)
      (2 * (if i = j then r i else 0) * Q i j) t := by
    have h (k : ι) : HasDerivAt (v k) (ricciSharp (F.S.metric t) x (v k t)) t :=
      G.ode t ht x _
    have he := PastGauge.ricci_moving_deriv F.onPast t ht hk x hb (h i) (h j)
    apply (he.pow 2).congr_deriv
    simp only [hv,hr,Q]
    norm_num
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hd i j))
  refine (hsum.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Iic_mem_nhds ht] with s hs
    exact hnorm s hs
  · simp [mul_ite,ite_mul,Q]

end AncientKRF.TwoPlanes
end
