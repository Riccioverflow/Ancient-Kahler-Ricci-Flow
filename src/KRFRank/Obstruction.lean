import KRFSphere.Exact
import KRFRank.Slices

/-! # An exact Kähler form cannot stay uniformly comparable to a nonflat blowdown -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace Backward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [ConnectedSpace M]

open Set

open DifferentialGeometry.Geometry.Metric.Convergence


open Product Whole DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
set_option backward.isDefEq.respectTransparency false

variable {P : PointedRiemannianManifold.{u} (𝓡 n)} {B : TangentJ (𝓡 n) P.M}
  {u : C^∞⟮𝓡 n, P.M; ℝ⟯} {V : ℕ → TangentJ (𝓡 n) P.M}
  {p : M} {T : ℕ → ℝ} {ht : ∀ i, 0 < T i}

open Sphere


open DifferentialGeometry.DifferentialForm (exteriorDerivative)
variable {d : ℕ} {c : ℝ} {g q : SmoothRiemannianMetric (𝓡 n) M} {ε D : ℝ}

/-- Exactness of the fundamental two-form, expressed by a global smooth one-form. -/
def ExactForm (g : SmoothRiemannianMetric (𝓡 n) M) (J : TangentJ (𝓡 n) M) : Prop :=
  ∃ α : DifferentialForm (𝓡 n) M 1, ∀ x v w,
    exteriorDerivative α x ![v,w] = g.inner x (J x v) w

/-- A bound on distortion. The overall scale may vary with the point. -/
def DistortionBound (g q : SmoothRiemannianMetric (𝓡 n) M) (D : ℝ) : Prop :=
  ∀ x, ∃ r > (0:ℝ), ∀ v : TangentSpace (𝓡 n) x,
    r * g.inner x v v ≤ q.inner x v v ∧ q.inner x v v ≤ D * r * g.inner x v v

omit [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] in
theorem positive_pair (hd : DistortionBound g q D) (he : D*ε < 1/2)
    {x : M} {v w : TangentSpace (𝓡 n) x} {b : ℝ} (hb : 0 < b)
    (ht : (1/4:ℝ) * b ≤ g.inner x v w) (hw : g.inner x (v-w) (v-w) ≤ ε*b) :
    0 < q.inner x v w := by
  obtain ⟨r,hr,hq⟩ := hd x
  have h₁ := metric_inner_self_nonneg g x (v-w)
  have h₂ := (hq (v-w)).2
  have h₃ := (hq v).1
  have h₄ := (hq w).1
  have hd' : 0 ≤ D := by
    by_contra! h
    have hv : v ≠ 0 := by
      rintro rfl
      rw [map_zero] at ht
      exact (mul_pos (by norm_num : (0:ℝ) < 1/4) hb).not_ge ht
    exact (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h hr) (g.pos x v hv)).not_ge
      ((q.pos x v hv).le.trans (hq v).2)
  have hh : D*r*(ε*b) < r*((1/2)*b) := by
    linarith only [mul_lt_mul_of_pos_right he (mul_pos hr hb)]
  have hu := h₂.trans_lt ((mul_le_mul_of_nonneg_left hw (mul_nonneg hd' hr.le)).trans_lt hh)
  simp only [map_sub,sub_apply,g.symm x w v] at h₁
  simp only [map_sub,sub_apply,q.symm x w v] at hu
  have hsum : (1/2)*b ≤ g.inner x v v + g.inner x w w := by linarith only [ht,h₁]
  linarith only [h₃,h₄,hu,mul_le_mul_of_nonneg_left hsum hr.le]

omit [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] in
theorem ApproxSlice.not_exact {C : RicciFactor.{u} d c} [CompactSpace C.N]
    {f : C.N → M} (h : ApproxSlice C g J p ε f) (hn : 2 ≤ d)
    (hd : DistortionBound g q D) (he : D*ε < 1/2) : ¬ ExactForm q J := by
  rintro ⟨α,hα⟩
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  apply no_exact_pullback (C.solution.kahler 0 le_rfl) h.smooth α
  intro x v hv
  rw [hα]
  exact positive_pair hd he ((C.flow.S.metric 0).pos _ v hv) (h.tame x v) (h.defect x v)

omit [ConnectedSpace M] in
theorem DistortionBound.dilate {T : ℝ} (ht : 0 < T)
    (hd : DistortionBound (F.S.metric (-T)) q D) :
    DistortionBound ((F.dilate ht).metric 0) q D := by
  intro x
  obtain ⟨r,hr,hu⟩ := hd x
  refine ⟨r*T,mul_pos hr ht,fun v => ?_⟩
  rw [F.dilate_metric,zero_sub,mul_neg_one,scaleMetric_inner,
    mul_assoc r T,← mul_assoc T, mul_inv_cancel₀ ht.ne',one_mul,
    ← mul_assoc D r T,mul_assoc (D*r),← mul_assoc T,mul_inv_cancel₀ ht.ne',one_mul]
  exact hu v

end Backward
end AncientKRF
end
