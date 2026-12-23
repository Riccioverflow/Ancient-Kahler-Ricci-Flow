import FullKRF.SphereFocus
import FullKRF.SmithFrequency
import KRFRank.ParallelSymmetry
import DifferentialGeometry.Geometry.Exponential.Variation.BranchHessian

/-! # Transverse Jacobi eigenvalues from the parallel frame equation and the two poles -/
noncomputable section
open Bundle Manifold Set Filter
open scoped ContDiff Manifold ENNReal Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace AncientKRF
namespace Paper
namespace RoundSphere
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 n) x)]
  [IsRiemannianManifold (𝓡 n) X]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : X => TangentSpace (𝓡 n) x)]
  [CompactSpace X] [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
  (g : SmoothRiemannianMetric (𝓡 n) X) (hE : IsMetricNorm g)

include hE
local notation "geo" => intrinsicGeodesic g hE
local notation "En" => EuclideanSpace ℝ (Fin n)

open Symmetry
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Exponential.Variation
open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi

variable {p q : X} {s : X ≃ₘ⟮𝓡 n,𝓡 n⟯ X} {R B : ℝ} (h : Pole g hE p q s R B)
include h

set_option maxHeartbeats 3000000 in
theorem frequency_bound (hR : ParallelRadial g)
    {v : En} (hv : geo p v 1 = q) (hl : Real.sqrt (g.inner p v v) = dist p q)
    (e : Fin n → En) (he : ∀ i j, g.inner p (e i) (e j) = if i = j then 1 else 0)
    (i : Fin n) (hi : g.inner p v (e i) = 0)
    {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ j, radial g p (e i) (e j) v = if i = j then c else 0) :
    Real.pi^2 ≤ c := by
  let γ : ℝ → X := geo p v
  let V := curveVelocity (I := 𝓡 n) γ
  let Y := intrinsicJacobi g hE p v (e i)
  let DY := fun t => covDerivAlong (I := 𝓡 n) g γ Y t
  have hγ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 n) ∞ γ := intrinsicGeodesic_contMDiff g hE p v
  have hγ₂ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 n) (2 : ℕ∞) γ :=
    hγ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hγ₀ : γ 0 = p := intrinsicGeodesic_zero g hE p v
  have hV₀ : (V 0 : En) = v := intrinsicGeodesic_mfderiv_zero g hE p v
  have hVd (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) :
      DifferentiableAt ℝ (chartRepAt (I := 𝓡 n) γ V t) t :=
    Derivative.differentiableAt_chartRepAt_curveVelocity (hγ₂ t)
  have hVp (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) : covDerivAlong (I := 𝓡 n) g γ V t = 0 :=
    Derivative.covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two
      g γ t (hγ₂ t) (intrinsicGeodesic_isGeodesic g hE p v t)
  have hseed (a b : Fin n) : g.inner (γ 0) (e a) (e b) = if a = b then 1 else 0 := by
    rw [hγ₀,he]
  obtain ⟨F,hF₀,hFd,hFp,hFo⟩ := exists_parallel_orthonormal_frame_of_contMDiff g γ
    (N := 2) le_rfl hγ₂ one_pos e hseed
  have hY₁ : Y 1 = 0 := (intrinsic_jacobi_one g hE p v (e i)).trans (focus g hE h hv hl _ hi)
  have hD₀ : (DY 0 : En) = e i := intrinsic_jacobi_d0 g hE p v (e i)
  let f := fun t => g.inner (γ t) (F i t) (Y t)
  let d := fun t => g.inner (γ t) (F i t) (DY t)
  refine Smith.frequency hc f d ?_ ?_ ?_ ?_ ?_
  · dsimp only [f,Y]
    rw [intrinsicJacobi_zero,map_zero]
  · dsimp only [f]
    rw [hY₁,map_zero]
  · dsimp only [d]
    rw [hF₀,hD₀,hseed,ite_eq_left rfl]
  · intro t ht
    exact parInner_deriv (n := ∞) (by norm_num) g γ (F i) Y t (hγ t)
      (hFd i t ht) (intrinsicJacobi_diff g hE p v _ t).1 (hFp i t ht)
  intro t ht
  have hd := parInner_d2 (n := ∞) (by norm_num) g γ (F i) Y t (hγ t)
    (hFd i t ht) (intrinsicJacobi_diff g hE p v _ t).2 (hFp i t ht)
    (intrinsic_jacobi g hE p v (e i) t)
  let : Nonempty (Fin n) := ⟨i⟩
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ (TangentSpace (𝓡 n) (γ t)) := by
    rw [Fintype.card_fin]
    exact finrank_euclideanSpace_fin.symm
  rw [parInner_curv_expand g γ t F Y (hFo t ht) hcard i] at hd
  have hh (j : Fin n) : radial g (γ t) (F i t) (F j t) (V t) = if i = j then c else 0 := by
    rw [hR γ hγ₂ _ _ _ (hFd i) (hFd j) hVd (hFp i) (hFp j) hVp t ht,
      hF₀,hF₀,hV₀,hγ₀,ha]
  change HasDerivAt d (-(∑ j, g.inner (γ t) (F j t) (Y t) *
    radial g (γ t) (F i t) (F j t) (V t))) t at hd
  simpa only [hh,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,ite_mul,zero_mul,
    mul_comm,f] using hd

end RoundSphere

end Paper
end AncientKRF
end
