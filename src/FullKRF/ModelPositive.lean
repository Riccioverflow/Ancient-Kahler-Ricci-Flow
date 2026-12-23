import FullKRF.NullTrace
import FullKRF.ModelVolumeGap
import FullKRF.ModelVolumeODE
import FullKRF.ModelEntry

/-! # Exclusion of stationary flat factors from the compact part of Definition 3.4 -/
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

open TwoPlanes MeasureTheory
attribute [local instance] volumeMeas volumeBorel

section
variable [CompactSpace M]

theorem total_volume_lower (hc : F.Noncollapsed κ) (ht : t ≤ 0) {r : ℝ} (hr : 0 < r)
    (p : M) (hs : ∀ x, F.S.scalar t x ≤ 1/r^2) :
    κ*r^n ≤ totalVolume F t := by
  have he := ((hc t ht).volume p hr (fun y _ => hs y)).trans (measure_mono (Set.subset_univ _))
  rw [finrank_euclideanSpace_fin] at he
  have hf := (riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (F.S.metric t)).measure_univ_lt_top.ne
  simp only [totalVolume,flowIntegral,integral_const,smul_eq_mul,mul_one,Measure.real]
  exact (ENNReal.ofReal_le_iff_le_toReal hf).mp he

/-- Positivity is forced by κ-noncollapse, even without a bisectional
curvature condition, when the scalar is constant on each affine slice. -/
theorem AffineEvolution.positive (ha : AffineEvolution F) (hc : F.Noncollapsed κ)
    (hs : ∀ t < 0, ∀ x y, F.S.scalar t x = F.S.scalar t y)
    (ht : t ≤ 0) (x : M) (v : TangentSpace (𝓡 n) x) (hv : v ≠ 0) :
    0 < ricciTensor (F.S.metric t) x v v := by
  rw [ha.ricci ht]
  have hnn := ha.nonneg 0 le_rfl x v
  rw [metricRicciAt_apply_eq_ricciTensor] at hnn
  by_contra! hle
  have hz := hle.antisymm hnn
  have hd : 0 < n := by
    by_contra! hn
    have hp : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 0 := by
      rw [finrank_euclideanSpace_fin]; omega
    let : Subsingleton (EuclideanSpace ℝ (Fin n)) := (Module.finrank_zero_iff (R := ℝ)).mp hp
    exact hv (Subsingleton.elim (α := EuclideanSpace ℝ (Fin n)) _ _)
  have hb (T : ℝ) (hT : 0 < T) : 2*T * F.S.scalar (-T) x ≤ ((n-1:ℕ) : ℝ) := by
    rw [Nat.cast_sub hd,Nat.cast_one]
    exact ha.null_scalar hv hz hT
  have hu (T : ℝ) (ht' : 1 ≤ T) := volume_growth_of_scalar F x (fun _ hu y => hs _ hu y x) hb ht'
  apply volume_gap (V := fun T => totalVolume F (-T)) (hc 0 le_rfl).1 hb hu
  intro T hT r hr hR
  rw [Nat.sub_add_cancel hd]
  exact total_volume_lower hc (neg_nonpos.mpr hT.le) hr x
    (fun y => (hs _ (neg_lt_zero.mpr hT) y x).trans_le hR)

end

variable {m : ℕ}

theorem KahlerPresentation.positive (P : KahlerPresentation F J m) (hc : F.Noncollapsed κ)
    (ht : t ≤ 0) (x : P.A.X) (v : TangentSpace (𝓡 (2*P.k)) x) (hv : v ≠ 0) :
    0 < ricciTensor (P.A.flow.S.metric t) x v v :=
  AffineEvolution.positive P.A.canonical (P.noncollapsed hc)
    (fun _ h x y => (symmetry_of_hermitian P.A.symmetric h.le).scalar x y) ht x v hv

end Paper
end AncientKRF
end
