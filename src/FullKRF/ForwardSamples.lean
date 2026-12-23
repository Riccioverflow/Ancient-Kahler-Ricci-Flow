import FullKRF.ForwardVolume
import FullKRF.Extract

/-! # Controlled rescalings and compactness up to the terminal time -/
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

namespace Forward

structure Samples (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] where
  flow : ℕ → AncientFlow (𝓡 n) M
  point : ℕ → M
  bound : ℝ
  pos : 0 < bound
  upper : ∀ i, ∀ t ≤ (0:ℝ), ∀ x, rmNorm ((flow i).S.metric t) x ≤ bound
  κ : ℝ
  positive : 0 < κ
  lower : ∀ i, ∀ r : ℝ, 0 < r → r ≤ 1/2 → r^2 * bound ≤ 1 →
    VolumeAt ((flow i).S.metric 0) κ r

namespace Samples
variable (B : Samples n M)

theorem volume (r R : ℝ) (_hr : 0 < r) (hrR : r < R) (C : ℝ) (hC : 0 ≤ C) :
    ∃ a κ' : ℝ, 0 < a ∧ 0 < κ' ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ i in atTop, ∀ x ∈ riemannianClosedBallOf ((B.flow i).S.metric 0) (B.point i) r,
        ENNReal.ofReal (κ' * a ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) ≤
          riemannianVolumeMeasure (𝓡 n) M ((B.flow i).S.metric 0)
            (riemannianBallOf ((B.flow i).S.metric 0) x a) := by
  have hK := B.pos
  let a := min (1/2:ℝ) (min (R-r) (1/(C+B.bound+1)))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1/2 := min_le_left _ _
  have har : r + a ≤ R := by
    have : a ≤ R-r := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hac : a ^ 4 * C ^ 2 ≤ 1 := by
    have hh : a ≤ 1/(C+B.bound+1) := (min_le_right _ _).trans (min_le_right _ _)
    have h1 : a * C ≤ 1 := by
      nlinarith [(le_div_iff₀ (by positivity)).mp hh,mul_pos ha hK]
    have h2 : a^2 * C ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left h1 ha.le]
    have h3 := pow_le_pow_left₀ (mul_nonneg (sq_nonneg a) hC) h2 2
    nlinarith only [h3]
  have hb : a^2 * B.bound ≤ 1 := by
    have hh : a ≤ 1/(C+B.bound+1) := (min_le_right _ _).trans (min_le_right _ _)
    have h1 : a * B.bound ≤ 1 := by
      nlinarith [(le_div_iff₀ (by positivity)).mp hh,mul_nonneg ha.le hC]
    nlinarith [mul_le_mul_of_nonneg_left h1 ha.le]
  refine ⟨a,B.κ,ha,B.positive,har,hac,Eventually.of_forall fun i x _ => ?_⟩
  rw [ENNReal.ofReal_mul B.positive.le,ENNReal.ofReal_pow ha.le]
  exact B.lower i a ha ha' hb x

theorem compact [NeZero n] (i : ℕ) (R : ℝ) :
    IsCompact (riemannianClosedBallOf ((B.flow i).S.metric 0) (B.point i) R) := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : T3Space M := inferInstance
  exact ((B.flow i).complete 0 le_rfl).closedEBall_isCompact _ _

variable [NeZero n]

/-- Shi's local estimates on a fixed ball are uniform along the tail. -/
theorem derivatives (r : ℝ) (hr : 0 < r) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ i in atTop, ∀ t ∈ Icc (-r) 0,
      ∀ y ∈ riemannianClosedBallOf ((B.flow i).S.metric 0) (B.point i) r,
        curvDerivNorm m ((B.flow i).S.metric t) y ≤ D := by
  let K := B.bound
  let a := -(2*r)
  let R := 4*r
  let d := Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
  let τ := ((0:ℝ)-a)/4
  let L := Real.exp ((d:ℝ)^2 * K * (0-a))
  have hk : 0 < K := B.pos
  have hR : 0 < R := by unfold R; positivity
  have ha : a < 0 := by unfold a; linarith
  have hτ : 0 < τ := by unfold τ; linarith
  refine ⟨shiLocalUniformBound d m (K * τ) ((R / (4 * L)) * Real.sqrt K /
    (4 * Real.exp ((d:ℝ)^2 * K * τ))) * K / Real.sqrt τ ^ m,?_,?_⟩
  · exact div_nonneg (mul_nonneg (shiLocalUniformBound_nonneg _ _ _ _) hk.le) (by positivity)
  refine Eventually.of_forall fun i => ?_
  have hc : ∀ t ∈ Icc a 0, ∀ y ∈ riemannianClosedBallOf ((B.flow i).S.metric 0) (B.point i) R,
      curvDerivNormSq 0 ((B.flow i).S.metric t) y ≤ K^2 := by
    intro t ht y _
    have he := B.upper i t ht.2 y
    have he' := pow_le_pow_left₀ (show 0 ≤ rmNorm ((B.flow i).S.metric t) y from
      Real.sqrt_nonneg _) he 2
    rw [rmNorm_square] at he'
    exact he'
  intro t ht y hy
  apply shi_curvDerivNorm_on_terminal_ball (B.flow i).S (B.flow i).onPast ha hk hR
    (fun _ h => h.2) (fun _ h => h.2) (B.point i) (B.compact i R) hc m t _ y
  · rw [show R / 4 = r by unfold R; ring]
    exact hy
  · rw [show (a+0)/2 = -r by unfold a; ring]
    exact ht

end Samples

variable [T2Space (TangentBundle (𝓡 n) M)]

def Samples.terminal (B : Samples n M) : PointedRiemannianSeq.{u} (𝓡 n) :=
  ⟨fun i => { M := M, basepoint := B.point i, metric := (B.flow i).S.metric 0 }⟩

/-- The same maps are used at every time in each fixed closed slab. -/
structure Extract (B : Samples n M) where
  f : ℕ → ℕ
  mono : StrictMono f
  P : PointedRiemannianManifold.{u} (𝓡 n)
  maps : Convergence.PointedRiemannianConvergenceMaps B.terminal P f
  convergence : ∃ C : Convergence.MetricConvergenceData maps,
    ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData maps i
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

theorem Samples.extract [NeZero n] [ConnectedSpace M] (B : Samples n M) :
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
  obtain ⟨f,hf,P,F,conv,hc,hconn,htar,V,N,hball,hsrc,φ,hφ,he,g,h0,hsol,ψ,hψ,ht⟩ :=
    exists_ancient_pointed_flow_limit_of_local_solutions B.terminal
      (fun R _ => Eventually.of_forall (fun i => B.compact i R)) B.volume W h
      (fun _ => Eventually.of_forall (fun _ _ _ => trivial))
      (fun k => Eventually.of_forall (fun i => open_slab (B.flow i) (⊤ : Opens M)
        (show -((k+2:ℕ):ℝ) < 0 by exact neg_neg_of_pos (by positivity))))
      (fun _ => Eventually.of_forall (fun _ => rfl)) jets
      (fun _ _ => Eventually.of_forall (fun _ _ _ => rfl))
  exact ⟨⟨f,hf,P,F,conv,hc,hconn,htar,V,N,hball,hsrc,φ,hφ,he,⟨g⟩,h0,hsol,ψ,hψ,ht⟩⟩


end Forward

end Paper
end AncientKRF
end
