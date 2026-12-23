import FullKRF.ForwardMaximum

/-! # Absolute maxima of the linear tests on a compact time interval -/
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

variable {a i j k : ℝ} {D : ℝ → ℝ → ℂ → Prop} {Z : Set ℂ}

theorem upper_attained [CompactSpace M] (hb : b < 0) (hz : IsClosed Z)
    (hd : ∀ i j z, D i j z ↔ i = 1 ∧ j = 1 ∧ z ∈ Z)
    (he : ∃ x : M, ∃ u v : TangentSpace Iₙ x × TangentSpace Iₙ x,
      accepts D (F.S.metric b) u v ∧ L < upper (F.S.metric b) i j k u v)
    (hab : a ≤ b) :
    ∃ t ∈ Icc a b, ∃ x : M, ∃ u v : TangentSpace Iₙ x × TangentSpace Iₙ x,
      accepts D (F.S.metric t) u v ∧ L < upper (F.S.metric t) i j k u v ∧
      ∀ r ∈ Icc a b, BoundedBy D (F.S.metric r) i j k (upper (F.S.metric t) i j k u v) := by
  let V := fun (t : ℝ) (y : M) (u v : TangentSpace Iₙ y × TangentSpace Iₙ y) =>
    (t,bil (F.S.metric t) (starVec u) v,upper (F.S.metric t) i j k u v)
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
    simp only [V,upper,value_rm]
    exact hτ.continuousAt.prodMk (hz.prodMk (((continuousAt_const.mul hq.neg).add
      (continuousAt_const.mul hr')).add (continuousAt_const.mul hs.continuousAt)))
  have hp : Continuous (fun p : ℝ × ℂ × ℝ => p.2.1) := continuous_snd.fst
  have hy := hc.inter_right (hz.preimage hp)
  obtain ⟨y,z,w,hu,hv⟩ := he
  obtain ⟨h₁,h₂,h₃⟩ := (hd _ _ _).mp hu
  have hh : V b y z w ∈ dataOver F univ a b V ∩ (fun p : ℝ × ℂ × ℝ => p.2.1) ⁻¹' Z :=
    ⟨⟨b,⟨hab,le_rfl⟩,y,mem_univ _,z,w,h₁,h₂,rfl⟩,h₃⟩
  obtain ⟨_,⟨⟨t,ht,x,_,u,v,hu,hv',rfl⟩,hm⟩,hmax⟩ :=
    hy.exists_isMaxOn ⟨_,hh⟩ continuous_snd.snd.continuousOn
  refine ⟨t,ht,x,u,v,(hd _ _ _).mpr ⟨hu,hv',hm⟩,hv.trans_le (hmax hh),?_⟩
  intro r hr y z w h
  obtain ⟨ha,hb,hc⟩ := (hd _ _ _).mp h
  exact hmax (show V r y z w ∈ _ from ⟨⟨r,hr,y,mem_univ _,z,w,ha,hb,rfl⟩,hc⟩)

end Deform
end Isotropic

end Paper
end AncientKRF
end
