import KRFFactor.Fiber
import KRFComplex.Diagonal
import KRFSphere.Push

/-! # Smooth Kähler convergence on the factor
Uses the mixed-pair argument of H03 KRFBackward.Bisection and
the moving complex structures on the actual comparison charts.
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

open Parallel
open DifferentialGeometry.Geometry.Metric.Convergence
open Eternal (mixedPair algebraic)

theorem pulled_parallel (hk : F.Kahler J) :
    ∃ G : ℕ → SmoothRiemannianMetric (𝓡 n) c.P.M,
      MetricCInfConvergenceOnCompacts G c.P.metric c.P.metric ∧
      ∀ K : Set c.P.M, IsCompact K → ∀ᶠ i in atTop,
        ∀ x ∈ K, ParallelAt (G i) (c.pulledJ J i) x := by
  obtain ⟨G,hG,hm⟩ := c.models
  refine ⟨G,hG,fun K hK => ?_⟩
  filter_upwards [hm K hK,c.source hK] with i hi hd x hx
  obtain ⟨U,ho,hs,h⟩ := hi
  exact parallel_pullback (D := c.D i) (g := G i) (K := c.pulledJ J i)
    (ho.inter (c.D i).open_source) inter_subset_right
    (fun y hy => h y hy.1) (c.kahler_slice hk i)
    (fun y hy => c.intertwines hy.2) ⟨hs hx,hd hx⟩

theorem parallel (hk : F.Kahler J) (x : c.P.M) :
    ParallelAt c.P.metric (c.complex hk) x := by
  obtain ⟨G,hG,hp⟩ := c.pulled_parallel hk
  exact stable (K := c.pulledJ J) (J := c.complex hk) LinearLimit.cofinal
    hG (c.complex_limit hk) (fun K hK => (hp K hK).filter_mono LinearLimit.cofinal) x

theorem kahler (hk : F.Kahler J) : IsKahler c.P.metric (c.complex hk) where
  square := c.square hk
  orthogonal := c.orthogonal hk
  smooth Y hY x := (c.parallel hk x Y (Eventually.of_forall hY)).1
  parallel Y hY x := (c.parallel hk x Y (Eventually.of_forall hY)).2

theorem bk (hk : F.Kahler J) (hb : F.HasBK J) (x : c.P.M) :
    BKAt c.P.metric (c.complex hk) x := by
  apply (complexBK_iff ((c.kahler hk).identities x)).mpr
  intro u v
  let A : ℕ → Form (c.V x) := fun i =>
    let D := c.dmap i x
    (mixedPair (algebraic (c.slice i) (c.D i x)) (D u) (D v)).compl₁₂ D D
  let G := mixedPair (algebraic c.P.metric x) u v
  have ha : ∀ a b, Tendsto (fun i => A i a b) L (𝓝 (G a b)) :=
    fun a b => (c.tensor x u a v b).mono_left cofinal
  refine ge_of_tendsto (moving_form (g := A) (G := G) ha
    (c.complex_limit hk x u) (c.complex_limit hk x v))
      (Filter.Eventually.filter_mono cofinal ?_)
  filter_upwards [c.source (isCompact_singleton (x := x))] with i hi
  have hx := hi (mem_singleton x)
  let R := paperRm (c.slice i) (c.D i x)
  change 0 ≤ R (c.dmap i x u) (c.dmap i x (c.pulledJ J i x u))
    (c.dmap i x v) (c.dmap i x (c.pulledJ J i x v))
  rw [c.intertwines hx,c.intertwines hx]
  exact (complexBK_iff ((c.kahler_slice hk i).identities _)).mp (c.bk_slice hk hb i _) _ _

theorem bounded (hi : F.IsTypeI) :
    ∃ C > (0:ℝ), ∀ x, rmNorm c.P.metric x ≤ C := by
  obtain ⟨C,hC,h⟩ := AncientFlow.dilate_typeI hi
  refine ⟨C,hC,fun x => le_of_tendsto (c.riemann x) (Eventually.of_forall fun i => ?_)⟩
  have he := h _ (ht (c.σ i)) 0 zero_lt_one (c.D i x)
  rwa [sub_zero,div_one] at he

theorem smooth_complex (hk : F.Kahler J) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Parallel.SmoothCharts (c.pulledJ J ∘ ψ) (c.complex hk) := by
  let : ConnectedSpace c.P.M := c.conn
  obtain ⟨G,hG,hp⟩ := c.pulled_parallel hk
  exact Parallel.smooth_subsequence LinearLimit.cofinal hG (c.complex_limit hk) hp

/-- The excluded curves here live in the X-factor alone, including when the
product, rather than X, supplies the original volume bound. -/
theorem excludes_curves {g : SmoothRiemannianMetric (𝓡 n) M} {ρ : M → ℝ}
    (hk : IsKahler g J) (hr : Sphere.StrictPSH g J ρ)
    {K : Set c.P.M} (hK : IsCompact K) :
    ∀ᶠ i in atTop, ∀ v : ℂ → c.P.M, Sphere.Holomorphic (c.pulledJ J i) v →
      (∀ z, v z ∈ K) → ∀ x y, v x = v y := by
  filter_upwards [c.source hK] with i hi v hv hvs
  exact Sphere.constant_in_chart (φ := c.D i) hk hr hK
    (fun _ hy => (PartialDiffeomorph.isLocalDiffeomorphAt
      (𝓡 n) (𝓡 n) ∞ (c.D i) (hi hy)).contMDiffAt)
    (fun _ hx _ hy he => (c.D i).injOn (hi hx) (hi hy) he)
    (fun _ hy => c.intertwines (hi hy)) hv hvs

end MarkedLimit
end AncientKRF.Factor
end
