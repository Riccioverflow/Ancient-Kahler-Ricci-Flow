import FullKRF.EssentialSlice
import FullKRF.RealNormalization
import FullKRF.SymmetricCover
import FullKRF.RealFlatModel

/-! # Bounded scalar curvature controls the compact factor without assuming symmetry -/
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
open DifferentialGeometry.Geometry.Operator

def shrinkWidth (n : ℕ) (B : ℝ) := 2*(5*(n:ℝ)+Real.sqrt (4*B))

theorem shrinkWidth_nonneg (n : ℕ) (B : ℝ) : 0 ≤ shrinkWidth n B := by
  unfold shrinkWidth
  positivity

namespace CompactShrink
variable {k : ℕ} (C : CompactShrink.{u} k) {B : ℝ}

theorem potential_le (h : ∀ x, metricScalarAt C.g x ≤ B) (x : C.X) : C.ψ x ≤ B := by
  obtain ⟨z,_,hz⟩ :=
    isCompact_univ.exists_isMaxOn univ_nonempty C.ψ.contMDiff.continuous.continuousOn
  have hm : IsLocalMax (⇑C.ψ) z := Eventually.of_forall fun y => hz (mem_univ y)
  have hg : gradFun C.g C.ψ z = 0 := gradientFun_eq_zero_of_isLocalMax C.g hm
    (C.ψ.contMDiff.mdifferentiable (by simp) z)
  have ht := C.soliton.normalized z
  rw [normGradSqFun_def,hg,map_zero,add_zero] at ht
  exact (show C.ψ x ≤ C.ψ z from hz (mem_univ x)).trans (ht ▸ h z)

theorem diameter_of_scalar_bound (hk : k ≤ n) (h : ∀ x, metricScalarAt C.g x ≤ B)
    (x y : C.X) : riemannianEDistOf C.g x y ≤ ENNReal.ofReal (shrinkWidth n B) := by
  by_cases hz : k = 0
  · let : Subsingleton C.X := singleton_of_dim_zero hz
    rw [Subsingleton.elim x y,riemannianEDistOf_self]
    exact bot_le
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin k))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact hz⟩
  obtain ⟨p,_,hp⟩ :=
    isCompact_univ.exists_isMinOn univ_nonempty C.ψ.contMDiff.continuous.continuousOn
  let r := 5*(n:ℝ) + Real.sqrt (4*B)
  have hr : 0 ≤ r := by unfold r; positivity
  have hdist (z : C.X) : riemannianEDistOf C.g p z ≤ ENNReal.ofReal r := by
    have hu := normalizedGradientRicciSoliton_sq_distance_le_potential_of_isMinOn
      C.soliton.dg hp z
    rw [finrank_euclideanSpace_fin] at hu
    have hd : (max ((riemannianEDistOf C.g p z).toReal - 5 * (k:ℝ)) 0)^2 ≤ 4*B :=
      by linarith only [hu,C.potential_le h z]
    have he := Real.sqrt_le_sqrt hd
    rw [Real.sqrt_sq (le_max_right _ _)] at he
    have ht := (le_max_left ((riemannianEDistOf C.g p z).toReal - 5 * (k:ℝ)) 0).trans he
    rw [← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top C.g p z)]
    apply ENNReal.ofReal_le_ofReal
    unfold r
    linarith [show (k:ℝ) ≤ n by exact_mod_cast hk]
  refine (riemannianEDistOf_triangle C.g x p y).trans ?_
  rw [riemannianEDistOf_comm C.g x p,show shrinkWidth n B = r+r by unfold shrinkWidth r; ring,
    ENNReal.ofReal_add hr hr]
  exact add_le_add (hdist x) (hdist y)

end CompactShrink

namespace ShrinkCover
omit [SigmaCompactSpace M]
variable {f : C^∞⟮𝓡 n,M;ℝ⟯} (P : ShrinkCover G f)

theorem scalar (z : P.C.X × EuclideanSpace ℝ (Fin P.m)) :
    metricScalarAt G (P.projection z) = metricScalarAt P.C.g z.1 := by
  rw [← metricScalarAt_localPull G P.projection P.localD z,P.pull,
    metricScalarAt_productMetric,euclideanMetric_scalarCurvature,add_zero]

theorem compact_pos (h : ∀ z, 0 < metricScalarAt G z) : P.k ≠ 0 := by
  intro hk
  obtain ⟨x⟩ := (inferInstance : Nonempty P.C.X)
  have hp := h (P.projection (x,0))
  rw [P.scalar] at hp
  exact hp.ne' (metricScalarAt_eq_zero_of_metricRm04At_eq_zero P.C.g _
    (metricRm04At_eq_zero_of_finrank_le_one P.C.g (by rw [finrank_euclideanSpace_fin,hk]; decide) _))

theorem diameter {B : ℝ} (h : ∀ z, metricScalarAt G z ≤ B) (x y : P.C.X) :
    riemannianEDistOf P.C.g x y ≤ ENNReal.ofReal (shrinkWidth n B) := by
  apply P.C.diameter_of_scalar_bound (by have := P.dim; omega) _ x y
  intro z
  have hz := h (P.projection (z,0))
  rw [P.scalar] at hz
  exact hz

end ShrinkCover

end Paper
end AncientKRF
end
