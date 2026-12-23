import FullKRF.SphereMultiples
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Continuity

/-! # A minimizing segment to the opposite pole deforms in every initial direction -/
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

open DifferentialGeometry.Geometry.Metric.Coordinates

theorem geo_cont (p : X) :
    Continuous (fun z : En × ℝ => geo p z.1 z.2) := by
  have hc : Continuous (fun w : En => expMapIntrinsic g hE p w) :=
    expMapIntrinsic_continuous g hE p
  have he : (fun z : En × ℝ => geo p z.1 z.2) =
      (fun z : En × ℝ => expMapIntrinsic g hE p (z.2 • z.1)) := by
    funext z
    exact (intrinsicGeodesic_smul g hE p z.1 z.2).symm
  rw [he]
  exact hc.comp (continuous_snd.smul continuous_fst)

variable {p q : X} {s : X ≃ₘ⟮𝓡 n,𝓡 n⟯ X} {R B : ℝ} (h : Pole g hE p q s R B)
include h

theorem nearby_return {v : EuclideanSpace ℝ (Fin n)} (hv : geo p v 1 = q) (hl : Real.sqrt (g.inner p v v) = dist p q)
    {U : Set ℝ} (hU : U ∈ 𝓝 1) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ z : En × ℝ in 𝓝 (v,a), geo p z.1 z.2 = p →
      ∃ b ∈ U, geo p z.1 b = q := by
  by_cases he : geo p v a = p
  · obtain ⟨k,hk,rfl⟩ := even_period g hE h hv hl ha he
    let b := fun z : En × ℝ => z.2 / ((k:ℝ)*2)
    have hc : Continuous b := continuous_snd.div_const _
    have hb : b (v,(k:ℝ)*2) = 1 := div_self (by positivity)
    have ht : Tendsto b (𝓝 (v,(k:ℝ)*2)) (𝓝 1) := by rw [← hb]; exact hc.tendsto _
    have hz : Tendsto (fun z : En × ℝ => z.1) (𝓝 (v,(k:ℝ)*2)) (𝓝 v) := continuousAt_fst
    have hq : Tendsto (fun z => geo p z.1 (b z)) (𝓝 (v,(k:ℝ)*2)) (𝓝 q) := by
      simpa only [hv,Function.comp_def] using! ((geo_cont g hE p).tendsto (v,1)).comp
        (hz.prodMk_nhds ht)
    have h₂ : Tendsto (fun z => geo p z.1 (2*b z)) (𝓝 (v,(k:ℝ)*2)) (𝓝 p) := by
      have hm := (double_iff g hE h v 1).mpr (by rw [hv,h.fix])
      simpa only [hm,Function.comp_def] using! ((geo_cont g hE p).tendsto (v,2*1)).comp
        (hz.prodMk_nhds ((tendsto_const_nhds (x := (2:ℝ))).mul ht))
    have hd : Tendsto (fun z => (k:ℝ)*dist p (geo p z.1 (2*b z)))
        (𝓝 (v,(k:ℝ)*2)) (𝓝 0) := by
      simpa only [dist_self,mul_zero] using
        (tendsto_const_nhds (x := (k:ℝ))).mul ((tendsto_const_nhds (x := p)).dist h₂)
    filter_upwards [ht hU,hq (isOpen_ne.mem_nhds h.other),hd (gt_mem_nhds h.pos)] with z hz hn hd'
    intro hr
    have hh := divide_return g hE h z.1 (2*b z) k hk (le_of_lt hd') (by
      rw [show (k:ℝ)*(2*b z) = z.2 by dsimp only [b]; field_simp]
      exact hr)
    exact ⟨b z,hz,(h.fixed _ ((double_iff g hE h _ _).mp hh)).resolve_left hn⟩
  filter_upwards [((geo_cont g hE p).tendsto (v,a)) (isOpen_ne.mem_nhds he)] with z hz
  exact fun h' => False.elim (hz h')

theorem nearby_hit {v : EuclideanSpace ℝ (Fin n)} (hv : geo p v 1 = q) (hl : Real.sqrt (g.inner p v v) = dist p q)
    {U : Set ℝ} (hU : U ∈ 𝓝 1) :
    ∀ᶠ w : En in 𝓝 v, ∃ b ∈ U, geo p w b = q := by
  let L := fun w : En => Real.sqrt (g.inner p w w)
  have hL : Continuous L := by
    let A : En →L[ℝ] En →L[ℝ] ℝ := g.inner p
    exact (A.continuous.clm_apply continuous_id).sqrt
  have hp : 0 < L v := (dist_pos.mpr h.other.symm).trans_eq hl.symm
  have hu : ∀ᶠ w : En in 𝓝 v, ∀ a ∈ Icc R B, geo p w (a/L w) = p →
      ∃ b ∈ U, geo p w b = q := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro a ha
    have ht : ContinuousAt (fun z : En × ℝ => (z.1,z.2/L z.1)) (v,a) :=
      continuousAt_fst.prodMk (continuousAt_snd.div
        (hL.continuousAt.comp continuousAt_fst) hp.ne')
    exact ht.eventually (nearby_return g hE h hv hl hU (a/L v) (div_pos (h.pos.trans_le ha.1) hp))
  filter_upwards [hu,(hL.tendsto v) (lt_mem_nhds hp)] with w hw hpos
  have hw' : 0 < L w := hpos
  have h1 : Real.sqrt (g.inner p ((L w)⁻¹ • w) ((L w)⁻¹ • w)) = 1 := by
    rw [sqrt_inner_smul,abs_of_pos (inv_pos.mpr hw')]
    exact inv_mul_cancel₀ hw'.ne'
  obtain ⟨a,ha,he⟩ := h.returns _ h1
  rw [intrinsicGeo_smul_apply,inv_mul_eq_div] at he
  exact hw a ha he

end RoundSphere

end Paper
end AncientKRF
end
