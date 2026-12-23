import FullKRF.PicOpen

/-! # First failure of a strict complex sectional curvature inequality -/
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

open Harnack.Local
variable {a : ℝ}

theorem strict_failure_compact [CompactSpace M] (F : AncientFlow Iₙ M) (hb : b < 0) (s : ℝ) :
    IsCompact {t | t ∈ Icc a b ∧ ¬ Strict (F.S.metric t) s} := by
  let V := fun (t : ℝ) (y : M) (u v : TangentSpace Iₙ y × TangentSpace Iₙ y) =>
    (t,bil (F.S.metric t) (starVec u) v,pinch (F.S.metric t) s u v)
  have hc : IsCompact (dataOver F univ a b V) := by
    apply data_compact F isCompact_univ hb
    intro p τ m A B C D hτ hm ht hA hB hC hD
    have hB' : Slot Iₙ p m (fun q => -B q) := by
      simpa only [neg_one_smul] using hB.smul (continuousAt_const (y := (-1:ℝ)))
    have hz := bil_cont F hτ hm (fun q => (ht q).le) hA hB' hC hD
    have hq := sec_cont F hτ hm (fun q => (ht q).le) hA hB hC hD
    have hs : Continuous (fun q => metricScalarAt (F.S.metric (τ q)) (m q)) :=
      F.onPast.scalarCont.comp_continuous (f := fun q => (τ q,m q)) (hτ.prodMk hm)
        (fun q => ⟨(ht q).le,mem_univ _⟩)
    have hr (X : ∀ q, TangentSpace Iₙ (m q)) (h : Slot Iₙ p m X) :=
      ric_cont F hτ hm (fun q => (ht q).le) h h
    have hr' := ((hr A hA).add (hr B hB)).add ((hr C hC).add (hr D hD))
    exact hτ.continuousAt.prodMk (hz.prodMk ((hq.sub
      (continuousAt_const.mul hr')).add (continuousAt_const.mul hs.continuousAt)))
  let Y := {p : ℝ × ℂ × ℝ | p.2.1 = 0 ∧ p.2.2 ≤ 0}
  have hy : IsClosed Y :=
    (isClosed_eq continuous_snd.fst continuous_const).inter
      (isClosed_le continuous_snd.snd continuous_const)
  have hh := (hc.inter_right hy).image continuous_fst
  convert hh using 1
  ext t
  constructor
  · rintro ⟨ht,h⟩
    unfold Strict at h
    push Not at h
    obtain ⟨y,u,v,hu,hz⟩ := h
    exact ⟨V t y u v,⟨⟨t,ht,y,mem_univ _,u,v,hu.first,hu.second,rfl⟩,hu.perp,hz⟩,rfl⟩
  rintro ⟨_,⟨⟨r,hr,y,_,u,v,hu,hv,rfl⟩,hy'⟩,rfl⟩
  exact ⟨hr,fun h => (h y u v ⟨hu,hv,hy'.1⟩).not_ge hy'.2⟩

omit [SigmaCompactSpace M] in
theorem pinch_upper (G : SmoothRiemannianMetric Iₙ M) (s : ℝ) (u v : Cx) :
    upper G 1 s (-s^2) u v = -pinch G s u v := by
  rw [upper,pinch,value_rm]
  ring

omit [SigmaCompactSpace M] in
theorem Holds.supports_pinch (h : Holds G s) : supports orthoPair G 1 s (-s^2) := by
  intro y u v hu
  rw [pinch_upper,neg_nonpos]
  exact h _ _ _ ⟨hu.1,hu.2.1,hu.2.2⟩

theorem holds_endpoint (ht : t < 0) (ha : a < t)
    (hr : ∀ x, RealPropagation.RicNonneg (gₜ) x)
    (hp : ∀ r ∈ Ioo a t, Holds (F.S.metric r) s) : Holds (gₜ) s := by
  obtain ⟨P⟩ := F.past_gauge
  intro x u v hu
  have hv := (speed P ht (hr x) 1 s (-s^2) u v).continuousAt
  by_contra! hh
  let f (r : ℝ) := upper (F.S.metric r) 1 s (-s^2) (travel P t r u) (travel P t r v)
  have hpos : 0 < f t := by
    unfold f
    rw [travel_self,travel_self,pinch_upper,neg_pos]
    exact hh
  have hpos' : ∀ᶠ r in 𝓝[<] t, 0 < f r :=
    (show ContinuousAt f t from hv).continuousWithinAt.eventually (Ioi_mem_nhds hpos)
  obtain ⟨r,hr,h⟩ := (hpos'.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT ha))).exists
  have hr' := (h.2.trans ht).le
  apply hr.not_ge
  unfold f
  apply (hp _ h).supports_pinch
  have he : starVec (travel P t r u) = travel P t r (starVec u) := by
    simp [starVec,travel,move]
  rw [accepts,he,travel_mag P ht.le hr',travel_mag P ht.le hr',travel_bil P ht.le hr']
  exact ⟨hu.first,hu.second,hu.perp⟩

end Deform

end Isotropic

end Paper
end AncientKRF
end
