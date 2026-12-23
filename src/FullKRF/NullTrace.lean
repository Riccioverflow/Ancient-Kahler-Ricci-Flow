import FullKRF.CanonicalRicci

/-! # A strict scalar bound in the presence of a Ricci null direction -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Family
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Analysis.Spectral

omit [SigmaCompactSpace M] in
theorem trace_gap {x : M} {v : TangentSpace (𝓡 n) x} (hv : v ≠ 0)
    (hz : ricciTensor G x v v = 0) (hr : RealPropagation.RicNonneg G x)
    {a : ℝ} (hb : ∀ w : TangentSpace (𝓡 n) x, a * ricciTensor G x w w ≤ G.inner x w w) :
    a * metricScalarAt G x ≤ (n:ℝ)-1 := by
  obtain ⟨e,b,he,heig,_,hs⟩ := hr.eigenframe
  have hsome : ∃ i, G.inner x (e i) v ≠ 0 := by
    by_contra! hall
    have h0 : G.inner x v v = 0 := by
      have h := congrArg (G.inner x v) (e.sum_repr v)
      rw [← h,map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_smul,G.symm,hall,smul_zero]
    exact (G.pos x v hv).ne' h0
  obtain ⟨i,hi⟩ := hsome
  have h₀ : b i = 0 := by
    have hc := hr.cauchy (e i) v
    rw [hz,mul_zero] at hc
    have h0 : ricciTensor G x (e i) v = 0 := by nlinarith
    rw [← inner_ricEndoRaisedFib,heig,map_smul,smul_apply,smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_right hi
  have hu (j) : a * b j ≤ 1 := by
    have hd := hb (e j)
    rw [← inner_ricEndoRaisedFib,heig,map_smul,smul_apply,smul_eq_mul,he,ite_eq_left rfl,
      mul_one] at hd
    exact hd
  have hsum : 1 ≤ ∑ j, (1-a*b j) := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun j => 1-a*b j)
      (fun j _ => sub_nonneg.mpr (hu j)) (Finset.mem_univ i)
    simpa only [h₀,mul_zero,sub_zero] using h
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,hs,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,finrank_euclideanSpace_fin,nsmul_eq_mul,mul_one] at hsum
  linarith

theorem AffineEvolution.null_scalar (h : AffineEvolution F) {x : M}
    {v : TangentSpace (𝓡 n) x} (hv : v ≠ 0) (hz : ricciTensor (F.S.metric 0) x v v = 0)
    {T : ℝ} (hT : 0 < T) : 2*T * F.S.scalar (-T) x ≤ (n:ℝ)-1 := by
  have ht := neg_lt_zero.mpr hT
  have he : ricciTensor (F.S.metric (-T)) x v v = 0 := (h.ricci ht.le x v v).trans hz
  exact trace_gap hv he (h.nonneg _ ht.le x) (fun w => by
    simpa only [neg_neg] using h.pointwise ht x w)

end Paper
end AncientKRF
end
