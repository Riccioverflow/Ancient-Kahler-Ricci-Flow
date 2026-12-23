import FullKRF.LeafDiameter
import DifferentialGeometry.Geometry.Metric.Product.Completeness
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness

/-! # Product coordinates, leaves and the tubes of Lemma 3.6 -/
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

/-- A global product chart singling out one compact factor. The other
coordinates are kept together, so that the same definitions apply to
different orderings of an arbitrary product. -/
structure LeafProduct (G : SmoothRiemannianMetric (𝓡 n) M) where
  d : ℕ
  X : Type u
  [top : TopologicalSpace X]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [smooth : IsManifold (𝓡 d) ∞ X]
  [sep : T2Space X]
  [compact : CompactSpace X]
  [conn : ConnectedSpace X]
  g : SmoothRiemannianMetric (𝓡 d) X
  l : ℕ
  Z : Type u
  [ztop : TopologicalSpace Z]
  [zcharts : ChartedSpace (EuclideanSpace ℝ (Fin l)) Z]
  [zsmooth : IsManifold (𝓡 l) ∞ Z]
  [zsep : T2Space Z]
  h : SmoothRiemannianMetric (𝓡 l) Z
  e : (X × Z) ≃ₘ⟮(𝓡 d).prod (𝓡 l),𝓡 n⟯ M
  metric : pullbackMetricCross G e = g.prod h

attribute [instance] LeafProduct.top LeafProduct.charts LeafProduct.smooth LeafProduct.sep
  LeafProduct.compact LeafProduct.conn LeafProduct.ztop LeafProduct.zcharts
  LeafProduct.zsmooth LeafProduct.zsep

namespace LeafProduct
omit [SigmaCompactSpace M] [T2Space M]
variable (P : LeafProduct G) {p q : M} {a r R D : ℝ} {m : ℕ}

structure Einstein (P : LeafProduct G) (m : ℕ) (R : ℝ) : Prop where
  lower : 2 ≤ P.d
  upper : P.d ≤ 2*m
  equation : ∀ x (v : TangentSpace (𝓡 P.d) x),
    ricciTensor P.g x v v = R/P.d * P.g.inner x v v

def Small (P : LeafProduct G) (D : ℝ) : Prop :=
  ∀ x y : P.X, riemannianEDistOf P.g x y ≤ ENNReal.ofReal D

theorem Einstein.small {P : LeafProduct G} (h : P.Einstein m R) (ha : 0 < a) (hr : a ≤ R) :
    P.Small (leafDiameter m a) :=
  leaf_diameter h.lower h.upper ha hr h.equation

def tube (p : M) (r : ℝ) : Set M :=
  {q | (P.e.symm q).2 ∈ riemannianBallOf P.h (P.e.symm p).2 r}

def leaf (q : M) : ContinuousMap P.X M :=
  ⟨fun x => P.e (x,(P.e.symm q).2),P.e.continuous.comp (continuous_id.prodMk continuous_const)⟩

theorem leaf_self (q : M) : P.leaf q (P.e.symm q).1 = q := P.e.apply_symm_apply q

theorem dist (p q : M) : riemannianEDistOf G p q =
    riemannianEDistOf (P.g.prod P.h) (P.e.symm p) (P.e.symm q) := by
  rw [← P.metric,riemannianEDistOf_pullbackMetricCross,P.e.apply_symm_apply,P.e.apply_symm_apply]

theorem ball_subset_tube (p : M) (r : ℝ) : riemannianBallOf G p r ⊆ P.tube p r := by
  intro q hq
  change riemannianEDistOf G p q < _ at hq
  rw [P.dist] at hq
  exact lt_of_le_of_lt (riemannianEDistOf_snd_le_prod _ _ _ _) hq

theorem leaf_dist (q : M) (x : P.X) :
    riemannianEDistOf G q (P.leaf q x) = riemannianEDistOf P.g (P.e.symm q).1 x := by
  change riemannianEDistOf G q (P.e (x,(P.e.symm q).2)) = _
  rw [P.dist,P.e.symm_apply_apply]
  exact riemannianEDistOf_prod_left _ _ _ _ _

theorem tube_subset_ball (hs : P.Small D) (hd : 0 ≤ D) (hr : 0 < r) (hb : D+r < R) :
    P.tube p r ⊆ riemannianBallOf G p R := by
  intro q hq
  let x := (P.e.symm p).1
  have hz : riemannianEDistOf G p (P.leaf q x) < ENNReal.ofReal r := by
    change riemannianEDistOf G p (P.e (x,(P.e.symm q).2)) < _
    rw [P.dist,P.e.symm_apply_apply]
    exact (riemannianEDistOf_prod_right _ _ _ _ _).trans_lt hq
  have hx : riemannianEDistOf G (P.leaf q x) q ≤ ENNReal.ofReal D := by
    rw [riemannianEDistOf_comm,P.leaf_dist]
    exact hs _ _
  apply lt_of_le_of_lt (riemannianEDistOf_triangle G p (P.leaf q x) q)
  apply lt_of_le_of_lt (add_le_add hz.le hx)
  rw [← ENNReal.ofReal_add hr.le hd,add_comm]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr hb

end LeafProduct

end Paper
end AncientKRF
end
