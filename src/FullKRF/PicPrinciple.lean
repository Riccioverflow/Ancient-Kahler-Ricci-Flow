import FullKRF.PicEigenTest
import FullKRF.PicMaximum

/-! # The contact inequalities for scalar-normalized curvature tests -/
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

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

def Inward (G : SmoothRiemannianMetric Iₙ M) : Prop :=
  ∀ (P : ℝ → ℝ → ℂ → Prop) (a b c : ℝ), supports P G a b c →
    ∀ x : M, ∀ u v : TangentSpace Iₙ x × TangentSpace Iₙ x,
    accepts P G u v → upper G a b c u v = 0 → 0 ≤ source G a b c u v

theorem inward_of_past [NeZero n] (ht : t < 0) (hr : ∀ x, RealPropagation.RicNonneg (gₜ) x)
    (hp : ∀ P a b c, supports P (gₜ) a b c →
      ∀ s ≤ t, supports P (F.S.metric s) a b c) : Inward (gₜ) := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  exact fun P a b c h x _ _ hu hm => maximum ht (hr x) hu hm (hp P a b c h)


def Contact (G : SmoothRiemannianMetric Iₙ M) (P : ℝ → ℝ → ℂ → Prop) (a b c : ℝ) :=
  supports P G a b c → ∀ x : M, ∀ u v : TangentSpace Iₙ x × TangentSpace Iₙ x,
    accepts P G u v → upper G a b c u v = 0 → 0 ≤ source G a b c u v

def unitPair (a b : ℝ) (_ : ℂ) : Prop := a = 1 ∧ b = 1
def orthoPair (a b : ℝ) (z : ℂ) : Prop := a = 1 ∧ b = 1 ∧ z = 0

theorem contact_of_interval [NeZero n] {a i j k : ℝ} {P : ℝ → ℝ → ℂ → Prop}
    (ht : t < 0) (hr : ∀ x, RealPropagation.RicNonneg (gₜ) x)
    (ha : a < t) (hp : ∀ r ∈ Ioo a t, supports P (F.S.metric r) i j k) :
    Contact (gₜ) P i j k := by
  let : NeZero rnk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  intro hs x u v hu hm
  have htime := time (F := F) ht (hr x) hu hm (by
    filter_upwards [Ioo_mem_nhdsLT ha] with r hr'
    exact hp r hr')
  linarith only [htime,spatial_bound ht hs hu hm]

omit [SigmaCompactSpace M]

theorem Contact.nonpositive (hi : Contact G orthoPair 1 s (-s^2)) (hp : Holds G s)
    (h : Balanced G u v) (hz : pinch G s u v = 0) :
    2 * value (curvatureQuadraticCombination G (metricRm04 G) x) u v -
      2*s * (con G u + con G v) + 2*s^2 * normSq0S G x 2 (metricRicciAt G x) ≤ 0 := by
  let P := fun (a b : ℝ) (z : ℂ) => a = 1 ∧ b = 1 ∧ z = 0
  have he (x : M) (u v : TangentSpace Iₙ x × TangentSpace Iₙ x) :
      upper G 1 s (-s^2) u v = -pinch G s u v := by
    rw [upper,pinch,value_rm]
    ring
  have hs : supports P G 1 s (-s^2) := by
    intro y z w h
    rw [he,neg_nonpos]
    exact hp y z w ⟨h.1,h.2.1,h.2.2⟩
  have hh := hi hs x u v ⟨h.first,h.second,h.perp⟩
    (by rw [he,hz,neg_zero])
  unfold source at hh
  linarith only [hh]

theorem Contact.strict (hi : Contact G orthoPair 1 s (-s^2)) (hp : Holds G s) (hr : floor G s)
    (hs : 0 < s) (hs' : (n:ℝ)*s ≤ 1) (ht : 0 < metricScalarAt G x)
    (hn : RealPropagation.RicNonneg G x)
    (h : Balanced G u v) : 0 < pinch G s u v := by
  refine (hp x u v h).lt_of_ne ?_
  intro hz
  obtain ⟨E,l,he,hl,_,hT⟩ := hn.eigenframe
  obtain ⟨z,rfl⟩ := lift_onto he u
  obtain ⟨w,rfl⟩ := lift_onto he v
  have hzw := (lift_balanced he z w).mp h
  have hq := hi.nonpositive hp h hz.symm
  rw [con_lift he hl,con_lift he hl,norm_eigen he hl,← value_reaction he] at hq
  have hT' : tr l = metricScalarAt G x := hT
  have hh := strict_reaction (frame_bianchi E (Eternal.algebraic _ _))
    (ric_coordinates he hl) hs (by rwa [Fintype.card_fin,finrank_euclideanSpace_fin])
    (hT'.trans_gt ht) (by rw [hT']; exact eigen_floor hr he hl)
    (positive he hl hT' hp) hzw ((pinch_lift he hl hT' hzw).symm.trans hz.symm)
  exact hh.not_ge hq

theorem Inward.nonpositive (hi : Inward G) (hp : Holds G s)
    (h : Balanced G u v) (hz : pinch G s u v = 0) :
    2 * value (curvatureQuadraticCombination G (metricRm04 G) x) u v -
      2*s * (con G u + con G v) + 2*s^2 * normSq0S G x 2 (metricRicciAt G x) ≤ 0 :=
  Contact.nonpositive (hi orthoPair 1 s (-s^2)) hp h hz

theorem Inward.strict (hi : Inward G) (hp : Holds G s) (hr : floor G s)
    (hs : 0 < s) (hs' : (n:ℝ)*s ≤ 1) (ht : 0 < metricScalarAt G x)
    (hn : RealPropagation.RicNonneg G x)
    (h : Balanced G u v) : 0 < pinch G s u v :=
  Contact.strict (hi orthoPair 1 s (-s^2)) hp hr hs hs' ht hn h

end Deform

end Isotropic

end Paper
end AncientKRF
end
