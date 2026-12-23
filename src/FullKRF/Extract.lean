import FullKRF.Jets
import FullKRF.Restriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.AncientPointedFlowLimit

/-! # Extracting a complete pointed limit from expanding terminal balls -/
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

def Blowups.terminal (B : Blowups J κ) : PointedRiemannianSeq.{u} (𝓡 n) :=
  ⟨fun i => { M := M, basepoint := B.point i, metric := (B.flow i).S.metric 0 }⟩

/-- The maps and the common subsequence are retained to pass the parallel
complex structure and the volume inequality to all slices at once. -/
structure Extract (B : Blowups J κ) where
  f : ℕ → ℕ
  mono : StrictMono f
  P : PointedRiemannianManifold.{u} (𝓡 n)
  maps : Convergence.PointedRiemannianConvergenceMaps B.terminal P f
  complete : MetricComplete P
  connected : ConnectedSpace P.M
  targets : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
    riemannianClosedBallOf ((B.flow (f i)).S.metric 0) (B.point (f i)) R ⊆ maps.target i
  V : ℕ → Opens P.M
  N : ℕ → ℕ
  balls : ∀ k, (V k : Set P.M) =
    riemannianBallOf P.metric P.basepoint (((k+1:ℕ):ℝ)/2)
  source : ∀ k j, N k ≤ j → (V k : Set P.M) ⊆ maps.source j
  φ : ∀ k j, N k ≤ j → V k → (⊤ : Opens M)
  localMap : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (φ k j hj)
  agree : ∀ k j (hj : N k ≤ j) (z : V k), (φ k j hj z : M) = maps.map j z
  S : SolutionFamily (I := 𝓡 n) (M := P.M)
  zero : S.metric 0 = P.metric
  solves : IsSolutionOn S (RealTimeInterval.infiniteClosed 0 0 le_rfl)
  ψ : ℕ → ℕ
  strict : StrictMono ψ
  tends : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
    ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
      metricDerivNormSupOn K p
        (localPullMetric (((B.flow (f (ψ i))).S.metric t).restrictOpen (⊤ : Opens M))
          (φ k (ψ i) hi) (localMap k (ψ i) hi))
        ((S.metric t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η

theorem Blowups.extract [NeZero n] [ConnectedSpace M] (B : Blowups J κ) :
    Nonempty (Extract B) := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let W : ∀ (_ i : ℕ), Opens (B.terminal.obj i).M := fun _ _ => ⊤
  let h := fun (_ i : ℕ) (t : ℝ) => ((B.flow i).S.metric t).restrictOpen (⊤ : Opens M)
  have jets (k m : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ i in atTop,
      ∀ t ∈ Icc (-((k+1:ℕ):ℝ)) 0, ∀ x : (⊤ : Opens M),
        (x : M) ∈ riemannianClosedBallOf ((B.flow i).S.metric 0) (B.point i) ((k+1:ℕ):ℝ) →
          curvDerivNorm m (h k i t) x ≤ D := by
    obtain ⟨D,hD,hd⟩ := B.derivatives ((k+1:ℕ):ℝ) (by positivity) m
    refine ⟨D,hD,?_⟩
    filter_upwards [hd] with i hi t ht x hx
    unfold h
    rw [curvDerivNorm_restrictOpen]
    exact hi t ht x hx
  obtain ⟨f,hf,P,F,_,hc,hconn,htar,V,N,hball,hsrc,φ,hφ,he,g,h0,hsol,ψ,hψ,ht⟩ :=
    exists_ancient_pointed_flow_limit_of_local_solutions B.terminal
      (fun R _ => Eventually.of_forall (fun i => B.compact i R)) B.volume W h
      (fun _ => Eventually.of_forall (fun _ _ _ => trivial))
      (fun k => Eventually.of_forall (fun i => open_slab (B.flow i) (⊤ : Opens M)
        (show -((k+2:ℕ):ℝ) < 0 by exact neg_neg_of_pos (by positivity))))
      (fun _ => Eventually.of_forall (fun _ => rfl)) jets
      (fun _ _ => Eventually.of_forall (fun _ _ _ => rfl))
  exact ⟨⟨f,hf,P,F,hc,hconn,htar,V,N,hball,hsrc,φ,hφ,he,⟨g⟩,h0,hsol,ψ,hψ,ht⟩⟩

end Paper
end AncientKRF
end
