import FullKRF.Tensors
import KRFEternal.Fiber

/-! # Time-independent limits of the pulled complex structures -/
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

open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable [T2Space (TangentBundle (𝓡 n) M)]
variable {B : Blowups J κ}
namespace Extract
open LinearLimit
variable (c : Extract B)

abbrev Tg (x : c.P.M) := TangentSpace (𝓡 n) x

def dmap (i : ℕ) (x : c.P.M) : Tg c x →ₗ[ℝ] TangentSpace (𝓡 n) (c.map i x) :=
  (mfderiv (𝓡 n) (𝓡 n) (c.map i) x).toLinearMap

theorem eventually_bijective (x : c.P.M) :
    ∀ᶠ i in atTop, Function.Bijective (dmap c i x) := by
  obtain ⟨N,hN⟩ := c.maps.source_subset (K := {x}) isCompact_singleton
  filter_upwards [eventually_ge_atTop N] with i hi
  have hx := hN (c.ψ i) (hi.trans (c.strict.id_le i)) (Set.mem_singleton x)
  let F : PartialDiffeomorph (𝓡 n) (𝓡 n) c.P.M M ∞ := c.maps.partialDiffeomorph (c.ψ i)
  have h := PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ F (x := x) hx
  exact (h.mfderivToContinuousLinearEquiv (by simp)).bijective

def pulledJ (i : ℕ) (x : c.P.M) : Tg c x →ₗ[ℝ] Tg c x := by
  classical
  exact if h : Function.Bijective (dmap c i x) then
    ((LinearEquiv.ofBijective _ h).symm.toLinearMap).comp ((J (c.map i x)).comp (dmap c i x))
  else 0

theorem intertwines (x : c.P.M) :
    ∀ᶠ i in atTop, ∀ v : Tg c x,
      dmap c i x (pulledJ c i x v) = J (c.map i x) (dmap c i x v) := by
  filter_upwards [eventually_bijective c x] with i hi v
  unfold pulledJ
  rw [dite_eq_left hi]
  exact (LinearEquiv.ofBijective (dmap c i x) hi).apply_symm_apply _

theorem good_times {t : ℝ} (ht : t ≤ 0) :
    ∀ᶠ i in atTop, IsKahler ((B.flow (c.index i)).S.metric t) J ∧
      ∀ y, BKAt ((B.flow (c.index i)).S.metric t) J y := by
  exact Eventually.of_forall fun i =>
    ⟨(B.data (c.index i)).kahler t ht,(B.data (c.index i)).bk t ht⟩

def pulledForm (i : ℕ) (t : ℝ) (x : c.P.M) : Form (Tg c x) :=
  (Eternal.form ((B.flow (c.index i)).S.metric t) (c.map i x)).compl₁₂ (dmap c i x) (dmap c i x)

theorem form_limit {t : ℝ} (ht : t ≤ 0) (x : c.P.M) (u v : Tg c x) :
    Tendsto (fun i => pulledForm c i t x u v) L (𝓝 (Eternal.form (c.S.metric t) x u v)) :=
  (pull_converges c ht x u v).mono_left cofinal

theorem pulled_orthogonal {t : ℝ} (ht : t ≤ 0) (x : c.P.M) :
    ∀ᶠ i in L, ∀ u v : Tg c x,
      pulledForm c i t x (pulledJ c i x u) (pulledJ c i x v) = pulledForm c i t x u v := by
  apply Filter.Eventually.filter_mono cofinal
  filter_upwards [intertwines c x, good_times c ht] with i hi h u v
  let a := ((B.flow (c.index i)).S.metric t).inner (c.map i x)
  change a (dmap c i x (pulledJ c i x u)) (dmap c i x (pulledJ c i x v)) =
    a (dmap c i x u) (dmap c i x v)
  rw [hi, hi]
  exact h.1.orthogonal _ _ _

theorem fiber_exists (x : c.P.M) :
    ∃ A : Tg c x →ₗ[ℝ] Tg c x, ∀ v, Tendsto (fun i => pulledJ c i x v) L (𝓝 (A v)) :=
  endomorphism_limit (g := fun i => pulledForm c i 0 x) (G := Eternal.form (c.S.metric 0) x)
    (form_limit c le_rfl x) (fun v hv => (c.S.metric 0).pos x v hv) (fun i => pulledJ c i x)
    ((pulled_orthogonal c le_rfl x).mono (fun _ h v => h v v))

def complex : TangentJ (𝓡 n) c.P.M := fun x => (fiber_exists c x).choose

theorem complex_limit (x : c.P.M) (v : Tg c x) :
    Tendsto (fun i => pulledJ c i x v) L (𝓝 (complex c x v)) :=
  (fiber_exists c x).choose_spec v

theorem square (x : c.P.M) (v : Tg c x) :
    complex c x (complex c x v) = -v := by
  apply tendsto_nhds_unique (moving (A := fun i => pulledJ c i x) (B := complex c x)
    (complex_limit c x) (complex_limit c x v))
  refine tendsto_const_nhds.congr' (Filter.Eventually.filter_mono cofinal ?_)
  filter_upwards [intertwines c x, eventually_bijective c x, good_times c (le_refl 0)] with i hi he h
  apply he.1
  rw [map_neg,hi,hi,h.1.square]

theorem orthogonal {t : ℝ} (ht : t ≤ 0) (x : c.P.M) (u v : Tg c x) :
    (c.S.metric t).inner x (complex c x u) (complex c x v) = (c.S.metric t).inner x u v := by
  exact tendsto_nhds_unique
    (moving_form (g := fun i => pulledForm c i t x) (G := Eternal.form (c.S.metric t) x)
      (form_limit c ht x) (complex_limit c x u) (complex_limit c x v))
    ((form_limit c ht x u v).congr' ((pulled_orthogonal c ht x).mono fun _ h => (h u v).symm))

end Extract

end Paper
end AncientKRF
end
