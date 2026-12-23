import KRFFactor.Marked

/-! # Complex structures on the factor at the selected time
Adapted from H03 KRFBackward.Fiber. No κ-solution on the factor is used.
-/
noncomputable section
open Bundle Manifold Set Filter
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
namespace AncientKRF.Factor
set_option maxHeartbeats 1600000
variable {n : ℕ}
open scoped Eternal
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {T : ℕ → ℝ}
variable {o : M} {ht : ∀ i, 0 < T i}

namespace MarkedLimit
open LinearLimit
variable (c : MarkedLimit F o ht)

abbrev V (x : c.P.M) := TangentSpace (𝓡 n) x

def dmap (i : ℕ) (x : c.P.M) : V c x →ₗ[ℝ] TangentSpace (𝓡 n) (c.D i x) :=
  (mfderiv (𝓡 n) (𝓡 n) (c.D i) x).toLinearMap

def pulledJ (J : TangentJ (𝓡 n) M) (i : ℕ) : TangentJ (𝓡 n) c.P.M := by
  classical
  exact fun x => if h : Function.Bijective (c.dmap i x) then
    ((LinearEquiv.ofBijective _ h).symm.toLinearMap).comp ((J (c.D i x)).comp (c.dmap i x))
  else 0

theorem source {K : Set c.P.M} (hK : IsCompact K) :
    ∀ᶠ i in atTop, K ⊆ (c.D i).source :=
  (c.close K hK 1 zero_lt_one).mono fun _ h => h.1

theorem bijective {i : ℕ} {x : c.P.M} (hx : x ∈ (c.D i).source) :
    Function.Bijective (c.dmap i x) :=
  (PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (c.D i) hx).mfderivToContinuousLinearEquiv (by decide) |>.bijective

theorem intertwines {i : ℕ} {x : c.P.M} (hx : x ∈ (c.D i).source) (v : c.V x) :
    c.dmap i x (c.pulledJ J i x v) = J (c.D i x) (c.dmap i x v) := by
  have h := c.bijective hx
  unfold pulledJ
  rw [dite_eq_left h]
  exact (LinearEquiv.ofBijective (c.dmap i x) h).apply_symm_apply _

abbrev slice (i : ℕ) := (F.dilate (ht (c.σ i))).metric 0

theorem kahler_slice (hk : F.Kahler J) (i : ℕ) : IsKahler (c.slice i) J := by
  rw [slice,F.dilate_metric,zero_sub,mul_neg_one]
  exact (hk _ (neg_nonpos.mpr (ht _).le)).scale _

theorem bk_slice (hk : F.Kahler J) (hb : F.HasBK J) (i : ℕ) (x : M) :
    BKAt (c.slice i) J x := by
  rw [slice,F.dilate_metric,zero_sub,mul_neg_one]
  have hn := neg_nonpos.mpr (ht (c.σ i)).le
  exact (hb _ hn x).scale (hk _ hn) _

def pulledForm (i : ℕ) (x : c.P.M) : Form (c.V x) :=
  (Backward.form (c.slice i) (c.D i x)).compl₁₂ (c.dmap i x) (c.dmap i x)

theorem form_limit (x : c.P.M) (u v : c.V x) :
    Tendsto (fun i => c.pulledForm i x u v) L (𝓝 (Backward.form c.P.metric x u v)) :=
  (c.conv x u v).mono_left cofinal

theorem pulled_orthogonal (hk : F.Kahler J) (x : c.P.M) :
    ∀ᶠ i in L, ∀ u v : c.V x,
      c.pulledForm i x (c.pulledJ J i x u) (c.pulledJ J i x v) = c.pulledForm i x u v := by
  apply Filter.Eventually.filter_mono cofinal
  filter_upwards [c.source (isCompact_singleton (x := x))] with i hi u v
  have hh := c.intertwines (J := J) (hi (mem_singleton x))
  let a := (c.slice i).inner (c.D i x)
  change a (c.dmap i x (c.pulledJ J i x u)) (c.dmap i x (c.pulledJ J i x v)) =
    a (c.dmap i x u) (c.dmap i x v)
  rw [hh,hh]
  exact (c.kahler_slice hk i).orthogonal _ _ _

theorem fiber_exists (hk : F.Kahler J) (x : c.P.M) :
    ∃ A : c.V x →ₗ[ℝ] c.V x, ∀ v, Tendsto (fun i => c.pulledJ J i x v) L (𝓝 (A v)) :=
  endomorphism_limit (g := fun i => c.pulledForm i x) (G := Backward.form c.P.metric x)
    (c.form_limit x) (fun v hv => c.P.metric.pos x v hv) (fun i => c.pulledJ J i x)
    ((c.pulled_orthogonal hk x).mono (fun _ h v => h v v))

def complex (hk : F.Kahler J) : TangentJ (𝓡 n) c.P.M := fun x => (c.fiber_exists hk x).choose

theorem complex_limit (hk : F.Kahler J) (x : c.P.M) (v : c.V x) :
    Tendsto (fun i => c.pulledJ J i x v) L (𝓝 (c.complex hk x v)) :=
  (c.fiber_exists hk x).choose_spec v

theorem square (hk : F.Kahler J) (x : c.P.M) (v : c.V x) :
    c.complex hk x (c.complex hk x v) = -v := by
  apply tendsto_nhds_unique (moving (A := fun i => c.pulledJ J i x) (B := c.complex hk x)
    (c.complex_limit hk x) (c.complex_limit hk x v))
  refine tendsto_const_nhds.congr' (Filter.Eventually.filter_mono cofinal ?_)
  filter_upwards [c.source (isCompact_singleton (x := x))] with i hi
  have hx := hi (mem_singleton x)
  apply (c.bijective hx).1
  rw [map_neg,c.intertwines hx,c.intertwines hx,(c.kahler_slice hk i).square]

theorem orthogonal (hk : F.Kahler J) (x : c.P.M) (u v : c.V x) :
    c.P.metric.inner x (c.complex hk x u) (c.complex hk x v) = c.P.metric.inner x u v := by
  exact tendsto_nhds_unique
    (moving_form (g := fun i => c.pulledForm i x) (G := Backward.form c.P.metric x)
      (c.form_limit x) (c.complex_limit hk x u) (c.complex_limit hk x v))
    ((c.form_limit x u v).congr' ((c.pulled_orthogonal hk x).mono fun _ h => (h u v).symm))

end MarkedLimit
end AncientKRF.Factor
end
