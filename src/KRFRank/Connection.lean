import KRFRank.Gauge
import KRFRank.Pair

/-! # The heat equation of the pulled Ricci tensor with its actual induced connection. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 900000

open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open Set
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.MetricTrace
open CovariantDerivative

namespace PastGauge
variable (G : PastGauge S)

def pulled (t : ℝ) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  (G.U t x).symm.toContinuousLinearMap.comp
    ((ricciSharp (S.metric t) x).comp (G.U t x).toContinuousLinearMap)

omit [CompleteSpace E] [I.Boundaryless] in
theorem apply_pulled (t : ℝ) (x : M) (v : TangentSpace I x) :
    G.U t x (G.pulled t x v) = ricciSharp (S.metric t) x (G.U t x v) :=
  (G.U t x).apply_symm_apply _

omit [CompleteSpace E] [I.Boundaryless] in
theorem inner_pulled (t : ℝ) (ht : t ≤ 0) (x : M) (v w : TangentSpace I x) :
    (S.metric 0).inner x (G.pulled t x v) w =
      ricciTensor (S.metric t) x (G.U t x v) (G.U t x w) := by
  rw [← G.iso t ht, G.apply_pulled, inner_ricciSharp]

omit [CompleteSpace E] [I.Boundaryless] in
theorem rank_pulled (t : ℝ) (x : M) :
    Module.finrank ℝ (G.pulled t x).range =
      Module.finrank ℝ (ricciSharp (S.metric t) x).range := by
  let e := (G.U t x).toLinearEquiv
  have he : (G.pulled t x).range.map e.toLinearMap = (ricciSharp (S.metric t) x).range := by
    ext v
    constructor
    · rintro ⟨_,⟨w,rfl⟩,rfl⟩
      exact ⟨G.U t x w, (G.apply_pulled t x w).symm⟩
    · rintro ⟨w,rfl⟩
      obtain ⟨u,rfl⟩ := (G.U t x).surjective w
      exact ⟨_,⟨u,rfl⟩,G.apply_pulled t x u⟩
  rw [← he]
  exact (e.finrank_map_eq _).symm

omit [I.Boundaryless] in
theorem pulled_symm (t : ℝ) (ht : t ≤ 0) (x : M) (v w : TangentSpace I x) :
    (S.metric 0).inner x (G.pulled t x v) w =
      (S.metric 0).inner x v (G.pulled t x w) := by
  rw [(S.metric 0).symm x v, G.inner_pulled t ht, G.inner_pulled t ht, ricciTensor_symm]


omit [I.Boundaryless] [CompleteSpace E] in
theorem pulled_smooth_slice (t : ℝ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x : M => (⟨x, G.pulled t x⟩ :
      TotalSpace (E →L[ℝ] E) (fun y => TangentSpace I y →L[ℝ] TangentSpace I y))) :=
  (G.slice_inv t).clm_bundle_comp ((ricciSharp_contMDiff (S.metric t)).clm_bundle_comp (G.slice t))



open DifferentialGeometry.Geometry.TensorField

def pullCov (t : ℝ) : CovariantDerivative I E (TangentSpace I : M → Type _) :=
  CovariantDerivative.pullbackFiberwiseLinearEquiv
    (fun x => (G.U t x).toLinearEquiv)
    ((G.slice t).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).clm_bundle_map
    (metricCov (S.metric t))

def pulledForm (t : ℝ) (x : M) : Tensor0SSpace 2 I x :=
  tensor0SPullbackCLE 2 (G.U t x).toLinearEquiv (metricRicci (S.metric t) x)

omit [I.Boundaryless] in
theorem form_eval (t : ℝ) (x : M) (v w : TangentSpace I x) :
    G.pulledForm t x (vec2 v w) =
      ricciTensor (S.metric t) x (G.U t x v) (G.U t x w) := by
  rw [pulledForm, tensor0SPullbackCLE_apply, tensor0SPullbackCLM_apply]
  have hvec : (fun i => (G.U t x).toLinearEquiv (vec2 v w i)) =
      vec2 (G.U t x v) (G.U t x w) := by
    funext i
    fin_cases i <;> rfl
  rw [hvec, ← metricRicciAt_apply_eq_ricciTensor]
  rfl

omit [I.Boundaryless] in
theorem form_laplacian (t : ℝ) (x : M) (v w : TangentSpace I x) :
    rawBundleConnLap (S.metric t) ((G.pullCov t).multilinear 2)
        (G.pulledForm t) x (vec2 v w) =
      lapRic S t x (G.U t x v) (G.U t x w) := by
  have h := rawBundleConnLap_pullback_metricRicci_eq_roughLap0STensor
    (S.metric t) (G.U t) ((G.slice t).of_le (by simp)) x
  refine (congrArg (fun A : Tensor0SSpace 2 I x => A (vec2 v w)) h).trans ?_
  rw [lapRic_rough]
  rw [tensor0SPullbackCLE_apply, tensor0SPullbackCLM_apply]
  congr 1
  funext i
  fin_cases i <;> rfl


theorem form_heat (hs : IsSolutionOn S (RealTimeInterval.infiniteClosed 0 0 le_rfl))
    (t : ℝ) (ht : t < 0) (hk : IsKahler (S.metric t) J) (hb : ∀ x, BKAt (S.metric t) J x) (x : M)
    (v w : TangentSpace I x) :
    HasDerivAt (fun s => G.pulledForm s x (vec2 v w))
      (rawBundleConnLap (S.metric t) ((G.pullCov t).multilinear 2)
        (G.pulledForm t) x (vec2 v w) +
        2 * curvatureRicciContractionAt (S.metric t) x (vec2 (G.U t x v) (G.U t x w))) t := by
  rw [G.form_laplacian]
  simp_rw [G.form_eval]
  exact ricci_moving_deriv hs t ht hk x (hb x) (G.ode t ht x v) (G.ode t ht x w)



omit [I.Boundaryless] [CompleteSpace E] in
theorem cov_smooth (t : ℝ) : ContMDiffCovariantDerivative (G.pullCov t) ∞ := by
  exact ContMDiffCovariantDerivative.pullbackFiberwiseLinearEquiv
    (fun x => (G.U t x).toLinearEquiv) (G.slice t).clm_bundle_map
    (G.slice_inv t).clm_bundle_map (leviCivitaConnection (S.metric t))



omit [CompleteSpace E] [I.Boundaryless] in
theorem push_kernel (t : ℝ) (x : M) (v : TangentSpace I x) :
    v ∈ (G.pulled t x).ker ↔ G.U t x v ∈ (ricciSharp (S.metric t) x).ker := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  change G.pulled t x v = 0 ↔ ricciSharp (S.metric t) x (G.U t x v) = 0
  rw [← G.apply_pulled, map_eq_zero_iff _ (G.U t x).injective]

omit [CompleteSpace E] [I.Boundaryless] in
theorem kernel_invariant (t : ℝ)
    (hi : IsCovariantlyInvariantSubmoduleFamily (G.pullCov t) (fun y => (G.pulled t y).ker)) :
    IsCovariantlyInvariantSubmoduleFamily (leviCivitaConnection (S.metric t))
      (fun y => (ricciSharp (S.metric t) y).ker) := by
  intro Y O ho hy x hx v
  let W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun y => (G.U t y).symm (Y y), (G.slice_inv t).clm_bundle_apply Y.contMDiff⟩
  have hw (y : M) : G.U t y (W y) = Y y := (G.U t y).apply_symm_apply _
  have hmem (y : M) (hoy : y ∈ O) : W y ∈ (G.pulled t y).ker := by
    rw [G.push_kernel, hw]
    exact hy y hoy
  have hp := (G.push_kernel t x _).mp (hi W O ho hmem x hx v)
  have hcov : G.U t x ((G.pullCov t) W x v) =
      (leviCivitaConnection (S.metric t)) Y x v := by
    have hc := map_pullbackFiberwiseLinearEquiv_apply (fun y => (G.U t y).toLinearEquiv)
      ((G.slice t).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).clm_bundle_map
      (leviCivitaConnection (S.metric t)) W x v
    have hfun : (fun y => (G.U t y).toLinearEquiv (W y)) = ⇑Y := funext hw
    rw [hfun] at hc
    exact hc
  rw [hcov] at hp
  exact hp

end PastGauge
end AncientKRF
