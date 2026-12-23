import FullKRF.WindowSequence
import FullKRF.Extract

/-! # Pointed flow extraction on scalar-controlled terminal balls with varying manifolds -/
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

variable {n : ℕ} {κ b t : ℝ}
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {B : WindowSequence.{u} n κ}

namespace WindowSequence
variable (B : WindowSequence.{u} n κ) [NeZero n]

/-- Shi's local estimates on a fixed ball are uniform along the tail. -/
theorem derivatives (r : ℝ) (hr : 0 < r) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ i in atTop, ∀ t ∈ Icc (-r) 0,
      ∀ y ∈ riemannianClosedBallOf ((B.S i).metric 0) (B.point i) r,
        curvDerivNorm m ((B.S i).metric t) y ≤ D := by
  let K := 2 * (n:ℝ)^2 * B.bound
  let a := -(2*r)
  let R := 4*r
  let d := Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
  let τ := ((0:ℝ)-a)/4
  let L := Real.exp ((d:ℝ)^2 * K * (0-a))
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hb := B.pos
  have hk : 0 < K := by unfold K; positivity
  have hR : 0 < R := by unfold R; positivity
  have ha : a < 0 := by unfold a; linarith
  have hτ : 0 < τ := by unfold τ; linarith
  refine ⟨shiLocalUniformBound d m (K * τ) ((R / (4 * L)) * Real.sqrt K /
    (4 * Real.exp ((d:ℝ)^2 * K * τ))) * K / Real.sqrt τ ^ m,?_,?_⟩
  · exact div_nonneg (mul_nonneg (shiLocalUniformBound_nonneg _ _ _ _) hk.le) (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R),B.compact R hR] with i hi hcomp
  have hi' : R ≤ (i:ℝ) := hi
  have hc : ∀ t ∈ Icc a 0, ∀ y ∈ riemannianClosedBallOf ((B.S i).metric 0) (B.point i) R,
      curvDerivNormSq 0 ((B.S i).metric t) y ≤ K^2 := by
    intro t ht y hy
    have ht' : -(i:ℝ) ≤ t := by unfold a at ht; unfold R at hi'; linarith [ht.1]
    have he := B.estimate i ⟨ht',ht.2⟩ y (riemannianClosedBallOf_mono _ _ hi' hy)
    have he' := pow_le_pow_left₀ (show 0 ≤ rmNorm ((B.S i).metric t) y from
      Real.sqrt_nonneg _) he 2
    rw [rmNorm_square] at he'
    exact he'
  intro t ht y hy
  apply shi_curvDerivNorm_on_terminal_ball (B.S i) (B.solves i a
    (by unfold a; unfold R at hi'; linarith) ha) ha hk hR
    (fun _ h => h) (fun _ h => h) (B.point i) hcomp hc m t _ y
  · rw [show R / 4 = r by unfold R; ring]
    exact hy
  · rw [show (a+0)/2 = -r by unfold a; ring]
    exact ht

end WindowSequence

def WindowSequence.terminal (B : WindowSequence.{u} n κ) : PointedRiemannianSeq.{u} (𝓡 n) :=
  ⟨fun i => { M := B.M i, basepoint := B.point i, metric := (B.S i).metric 0 }⟩

/-- The maps and the common subsequence are retained to pass the parallel
complex structure and the volume inequality to all slices at once. -/
structure WindowExtraction (B : WindowSequence.{u} n κ) where
  f : ℕ → ℕ
  mono : StrictMono f
  P : PointedRiemannianManifold.{u} (𝓡 n)
  maps : Convergence.PointedRiemannianConvergenceMaps B.terminal P f
  complete : MetricComplete P
  connected : ConnectedSpace P.M
  targets : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
    riemannianClosedBallOf ((B.S (f i)).metric 0) (B.point (f i)) R ⊆ maps.target i
  V : ℕ → Opens P.M
  N : ℕ → ℕ
  balls : ∀ k, (V k : Set P.M) =
    riemannianBallOf P.metric P.basepoint (((k+1:ℕ):ℝ)/2)
  source : ∀ k j, N k ≤ j → (V k : Set P.M) ⊆ maps.source j
  φ : ∀ k j, N k ≤ j → V k → (⊤ : Opens (B.M (f j)))
  localMap : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (φ k j hj)
  agree : ∀ k j (hj : N k ≤ j) (z : V k), (φ k j hj z : B.M (f j)) = maps.map j z
  S : SolutionFamily (I := 𝓡 n) (M := P.M)
  zero : S.metric 0 = P.metric
  solves : IsSolutionOn S (RealTimeInterval.infiniteClosed 0 0 le_rfl)
  ψ : ℕ → ℕ
  strict : StrictMono ψ
  tends : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
    ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
      metricDerivNormSupOn K p
        (localPullMetric (((B.S (f (ψ i))).metric t).restrictOpen (⊤ : Opens (B.M (f (ψ i)))))
          (φ k (ψ i) hi) (localMap k (ψ i) hi))
        ((S.metric t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η

theorem WindowSequence.extract [NeZero n] (B : WindowSequence.{u} n κ) :
    Nonempty (WindowExtraction B) := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let W : ∀ (_ i : ℕ), Opens (B.terminal.obj i).M := fun _ _ => ⊤
  let h := fun (_ i : ℕ) (t : ℝ) => ((B.S i).metric t).restrictOpen (⊤ : Opens (B.M i))
  have jets (k m : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ i in atTop,
      ∀ t ∈ Icc (-((k+1:ℕ):ℝ)) 0, ∀ x : (⊤ : Opens (B.M i)),
        (x : B.M i) ∈ riemannianClosedBallOf ((B.S i).metric 0) (B.point i) ((k+1:ℕ):ℝ) →
          curvDerivNorm m (h k i t) x ≤ D := by
    obtain ⟨D,hD,hd⟩ := B.derivatives ((k+1:ℕ):ℝ) (by positivity) m
    refine ⟨D,hD,?_⟩
    filter_upwards [hd] with i hi t ht x hx
    unfold h
    rw [curvDerivNorm_restrictOpen]
    exact hi t ht x hx
  obtain ⟨f,hf,P,F,_,hc,hconn,htar,V,N,hball,hsrc,φ,hφ,he,g,h0,hsol,ψ,hψ,ht⟩ :=
    exists_ancient_pointed_flow_limit_of_local_solutions B.terminal
      B.compact B.volume W h
      (fun _ => Eventually.of_forall (fun _ _ _ => trivial))
      (fun k => (eventually_ge_atTop k).mono (fun i hi => B.restrict_slab i k hi))
      (fun _ => Eventually.of_forall (fun _ => rfl)) jets
      (fun _ _ => Eventually.of_forall (fun _ _ _ => rfl))
  exact ⟨⟨f,hf,P,F,hc,hconn,htar,V,N,hball,hsrc,φ,hφ,he,⟨g⟩,h0,hsol,ψ,hψ,ht⟩⟩

end Paper
end AncientKRF
end
