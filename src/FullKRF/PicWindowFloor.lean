import FullKRF.PicMinimum

/-! # Propagation of the least Ricci ratio while the curvature inequality holds -/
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
variable {a : ℝ} [CompactSpace M]

def ratioRange (F : AncientFlow Iₙ M) (a b : ℝ) : Set ℝ :=
  {r | ∃ t ∈ Icc a b, r ∈ ratios (F.S.metric t)}

theorem ratioRange_compact (hb : b < 0)
    (hp : ∀ t < 0, ∀ x, 0 < metricScalarAt (F.S.metric t) x) :
    IsCompact (ratioRange F a b) := by
  let V := fun (t : ℝ) (x : M) (u _ : TangentSpace Iₙ x) =>
    ((F.S.metric t).inner x u u,ricciTensor (F.S.metric t) x u u / metricScalarAt (F.S.metric t) x)
  have hc : IsCompact (pairRangeOver F univ a b V) := by
    apply pairRangeOver_compact F isCompact_univ hb
    intro p τ m A B hτ hm ht hA _
    have hs : Continuous (fun q => metricScalarAt (F.S.metric (τ q)) (m q)) :=
      F.onPast.scalarCont.comp_continuous (f := fun q => (τ q,m q)) (hτ.prodMk hm)
        (fun q => ⟨(ht q).le,mem_univ _⟩)
    have hg := ip_cont F hτ hm (fun q => (ht q).le) hA hA
    have hr := ric_cont F hτ hm (fun q => (ht q).le) hA hA
    exact hg.prodMk (hr.div hs.continuousAt (hp _ (ht p) _).ne')
  have hh := (hc.inter_right (isClosed_eq continuous_fst (continuous_const (y := (1:ℝ))))).image
    continuous_snd
  convert hh using 1
  ext r
  constructor
  · rintro ⟨t,ht,y,u,hu,rfl⟩
    refine ⟨V t y u 0,⟨⟨t,ht,y,mem_univ _,u,0,?_,rfl⟩,hu⟩,rfl⟩
    simp [weight,hu]
  rintro ⟨_,⟨⟨t,ht,y,_,u,v,_,rfl⟩,hu⟩,rfl⟩
  exact ⟨t,ht,y,u,hu,rfl⟩

theorem floor_interval [NeZero n] (hab : a ≤ b) (hb : b < 0)
    (hn : ∀ t < 0, ∀ x, RealPropagation.RicNonneg (F.S.metric t) x)
    (hp : ∀ t < 0, ∀ x, 0 < metricScalarAt (F.S.metric t) x)
    (hs : (n:ℝ)*s < 1) (ha : floor (F.S.metric a) s)
    (hc : ∀ r ∈ Icc a b, Holds (F.S.metric r) s) : floor (F.S.metric b) s := by
  refine ratio_floor (hp b hb) ?_
  intro z hz
  have hz' : z ∈ ratioRange F a b := ⟨b,⟨hab,le_rfl⟩,hz⟩
  obtain ⟨r,⟨t,ht,x,u,hu,hr⟩,hmin⟩ :=
    (ratioRange_compact hb hp).exists_isMinOn ⟨z,hz'⟩ continuous_id.continuousOn
  refine le_trans (b := r) ?_ (hmin hz')
  have ht' := ht.2.trans_lt hb
  have hru := (div_eq_iff (hp t ht' x).ne').mp hr
  rcases ht.1.eq_or_lt with he|hlt
  · subst t
    have hh := ha x u
    rw [hu,mul_one,hru] at hh
    exact le_of_mul_le_mul_right hh (hp a ht' x)
  have hf (d : ℝ) (hd : d ∈ Icc a b) : floor (F.S.metric d) r :=
    ratio_floor (hp d (hd.2.trans_lt hb)) fun w hw =>
      hmin (show w ∈ ratioRange F a b from ⟨d,hd,hw⟩)
  have hi : Contact (F.S.metric t) unitPair 0 (-1) (2*r) := by
    apply contact_of_interval ht' (hn t ht') hlt
    intro d hd y u v h
    have hh := hf d ⟨hd.1.le,hd.2.le.trans ht.2⟩
    unfold upper
    linarith only [hh.rho_bound u h.1,hh.rho_bound v h.2]
  exact hi.raise (hc _ ht) (hf _ ht) hs (hp t ht' x) (hn t ht' x) u hu hru

end Deform

end Isotropic

end Paper
end AncientKRF
end
