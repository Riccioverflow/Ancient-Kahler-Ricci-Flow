import FullKRF.SymmetricCover
import DifferentialGeometry.Geometry.Curvature.Product
import DifferentialGeometry.Geometry.Metric.Euclidean.Curvature

/-! # Intrinsic vertical and horizontal directions on the possibly singular fibration -/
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

namespace RealPresentation
omit [SigmaCompactSpace M]

/-- The eigenspace condition is defined on the quotient, independently of a lift. -/
def direction (g : SmoothRiemannianMetric (𝓡 n) M) (x : M) (c : ℝ)
    (v : TangentSpace (𝓡 n) x) : Prop :=
  ∀ w, ricciTensor g x v w = c * g.inner x v w

variable (P : RealPresentation G)
local notation "Iₚ" => ModelWithCorners.prod (𝓡 P.k) (𝓡 P.m)
local notation "D" => mfderiv Iₚ (𝓡 n) P.projection

theorem direction_iff (x : P.N.total P.m) (c : ℝ) (v : TangentSpace Iₚ x) :
    direction G (P.projection x) c (D x v) ↔
      ∀ w : TangentSpace Iₚ x, 1/2 * P.N.g.inner x.1 v.1 w.1 =
        c * (P.N.bar P.m).inner x v w := by
  have hs : Function.Surjective (D x) :=
    ((P.localD x).mfderivToContinuousLinearEquiv (by simp)).surjective
  unfold direction
  rw [hs.forall]
  apply forall_congr'
  intro w
  rw [← ricciTensor_localPull G P.projection P.localD,
    ← localPullMetric_inner G P.projection P.localD,P.pull]
  unfold RealFactor.bar
  rw [ricciTensor_productMetric,P.N.einstein,euclideanMetric_ricciTensor,add_zero]

theorem horizontal_iff (x : P.N.total P.m) (v : TangentSpace Iₚ x) :
    direction G (P.projection x) 0 (D x v) ↔ v.1 = 0 := by
  rw [P.direction_iff]
  constructor
  · intro h
    by_contra hn
    have he := h v
    have hp := P.N.g.pos x.1 v.1 hn
    linarith only [he,hp]
  · intro hv w
    simp [hv]

theorem vertical_iff (x : P.N.total P.m) (v : TangentSpace Iₚ x) :
    direction G (P.projection x) (1/2) (D x v) ↔ v.2 = 0 := by
  rw [P.direction_iff]
  unfold RealFactor.bar
  simp only [SmoothRiemannianMetric.prod_inner]
  constructor
  · intro h
    by_contra hn
    have he := h v
    have hp := (euclideanMetric (E := EuclideanSpace ℝ (Fin P.m))).pos x.2 v.2 hn
    linarith only [he,hp]
  · intro hv w
    simp [hv]

theorem orthogonal {x : M} {a b : TangentSpace (𝓡 n) x}
    (ha : direction G x (1/2) a) (hb : direction G x 0 b) : G.inner x a b = 0 := by
  have h := ricciTensor_symm G x a b
  rw [ha,hb] at h
  linarith only [h]

theorem unique_components {x : M} {a b c d : TangentSpace (𝓡 n) x}
    (ha : direction G x (1/2) a) (hb : direction G x 0 b)
    (hc : direction G x (1/2) c) (hd : direction G x 0 d)
    (he : a + b = c + d) : a = c ∧ b = d := by
  have hz : G.inner x (a-c) (a-c) = 0 := by
    have h := congrArg (fun v => ricciTensor G x v (a-c)) he
    simp only [map_add,add_apply] at h
    rw [ha,hb,hc,hd] at h
    rw [map_sub (G.inner x),sub_apply]
    linarith only [h]
  have h : a = c := by
    by_contra h
    exact (G.pos x (a-c) (sub_ne_zero.mpr h)).ne' hz
  rw [h] at he
  exact ⟨h,add_left_cancel he⟩

/-- The two components are unique on the base even above an orbifold
singularity. Every lift realizes them by the two product directions. -/
theorem tangent_split (P : RealPresentation G) (x : M) (v : TangentSpace (𝓡 n) x) :
    ∃! p : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x,
      p.1 + p.2 = v ∧ direction G x (1/2) p.1 ∧ direction G x 0 p.2 ∧
      G.inner x p.1 p.2 = 0 := by
  obtain ⟨z,rfl⟩ := P.surj x
  have hs : Function.Surjective (mfderiv ((𝓡 P.k).prod (𝓡 P.m)) (𝓡 n) P.projection z) :=
    ((P.localD z).mfderivToContinuousLinearEquiv (by simp)).surjective
  obtain ⟨u,rfl⟩ := hs v
  have ha := (P.vertical_iff z (u.1,0)).2 rfl
  have hb := (P.horizontal_iff z (0,u.2)).2 rfl
  have hu : ((u.1,0) : TangentSpace ((𝓡 P.k).prod (𝓡 P.m)) z) + (0,u.2) = u :=
    Prod.ext (add_zero u.1) (zero_add u.2)
  have he := (map_add (mfderiv ((𝓡 P.k).prod (𝓡 P.m)) (𝓡 n) P.projection z)
    (u.1,0) (0,u.2)).symm
  rw [hu] at he
  refine ⟨(_, _),⟨he,ha,hb,orthogonal ha hb⟩,?_⟩
  rintro ⟨c,d⟩ ⟨h,hc,hd,_⟩
  exact Prod.ext (unique_components hc hd ha hb (h.trans he.symm)).1
    (unique_components hc hd ha hb (h.trans he.symm)).2

end RealPresentation

end Paper
end AncientKRF
end
