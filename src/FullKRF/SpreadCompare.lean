import FullKRF.SpreadOuter

/-! # A scale-dependent lower bound at the center of an expanding ball -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M}

namespace ScalarSpread
open RealPropagation
open Propagation
open Harnack hiding clock penalty
open Harnack.Height Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {t r : ℝ} {x : M} {f : ℝ → M → ℝ}

set_option maxHeartbeats 1100000
variable [SigmaCompactSpace M] {F : AncientFlow I M} {K a b L B T : ℝ}

variable {q w P Z A c : ℝ} {N : ℕ}

variable [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]
  [T2Space (TangentBundle I M)]

theorem spread (hr : Nonneg F) (hk : Cap F K) (o : M)
    (hP : P = penalty (Module.finrank ℝ E) K)
    (hn : decay P < (N:ℝ)) (hq : 0 < q) (hc : 0 < c)
    (ha : a ≤ b) (hb : b < 0)
    (hi : ∀ y : M, radius F.S o a y ≤ 2*((2*P+1)*width a q a) →
      weight N a q c a ≤ F.S.scalar a y) :
    weight N a q c b ≤ F.S.scalar b o := by
  have hp : 0 ≤ P := hP.symm ▸ penalty_nn (Module.finrank ℝ E) K
  let d := radius F.S o
  let u := bump N P a q c d
  let R := 2*((2*P+1)*width a q b)
  have hcut (t : ℝ) (ht : t ∈ Icc a b) (x : M) (hx : F.S.scalar t x < u t x) :
      0 < cut (level P a q d t x) := by
    by_contra! h
    have h₁ := (hr t (ht.2.trans hb.le) x).scalar
    have hh : u t x = 0 := by
      unfold u bump
      rw [h.antisymm (cut_bounds _).1,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact hx.not_ge (hh.trans_le h₁)
  rw [← center F o N c hp hq ha hb.le]
  refine comparison (F := F) (f := u) (a := a) hb _
    ((F.complete b hb.le).closedEBall_isCompact o R) ?_ ?_ ?_ ?_ b ⟨ha,le_rfl⟩ o
  · intro t ht y
    exact bump_cont F o y N c hp hq ht.1 (ht.2.trans_lt hb)
  · intro t ht y hy
    have hd := inside hp hq ht.1 (hcut t ht y hy)
    have hdist : radius F.S o b y ≤ R :=
      (distance_mono_real hr o y ht.2 hb.le).trans (hd.trans
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (width_mono a q ht.2) (by positivity)) (by norm_num)))
    exact (ENNReal.ofReal_toReal (riemannianEDistOf_ne_top _ _ _)).symm.trans_le
      (ENNReal.ofReal_le_ofReal hdist)
  · intro y
    by_contra! h
    have h₁ := hi y (inside hp hq le_rfl (hcut a ⟨le_rfl,ha⟩ y h))
    exact h.not_ge ((mul_le_of_le_one_right (weight_pos N hc hq le_rfl).le
      (pow_le_one₀ (cut_bounds _).1 (cut_bounds _).2)).trans h₁)
  · intro t ht y hy
    exact bump_test hr hk o hP hq ht.1 (ht.2.trans_lt hb) hc hn
      (hcut t ⟨ht.1.le,ht.2⟩ y hy)

end ScalarSpread
end AncientKRF
end
