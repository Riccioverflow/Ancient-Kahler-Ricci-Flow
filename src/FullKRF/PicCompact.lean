import FullKRF.PicSign
import FullKRF.PicContinuity

/-! # Compactness of the set of candidate contact times -/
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

open Harnack.Local
open Orthogonal (WindowData)
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
variable {a : ℝ} {o : M} {W : ℝ → M → ℝ} {U : Set M} {k : ℝ → ℝ}

def reading (F : AncientFlow Iₙ M) (W : ℝ → M → ℝ) (k : ℝ → ℝ)
    (s : ℝ) (y : M) (u v : TangentSpace Iₙ y × TangentSpace Iₙ y) : ℝ × ℂ × ℝ :=
  let g := F.S.metric s
  (s,bil g u u,gauge g (W s y) (k s) u v)

theorem readings_compact (h : WindowData F.S a b o W U) (hk : Continuous k) (hb : b < 0) :
    IsCompact (dataOver F U a b (reading F W k)) := by
  apply data_compact F h.compact hb
  intro p τ m A B C D hτ hm ht ha hb hc hd
  have hn (q) := (ht q).le
  have hu := (ip_cont F hτ hm hn ha ha).add (ip_cont F hτ hm hn hb hb)
  have hv := (ip_cont F hτ hm hn hc hc).add (ip_cont F hτ hm hn hd hd)
  have hz := bil_cont F hτ hm hn ha hb ha hb
  have ho := (bil_cont F hτ hm hn ha hb hc hd).norm.pow 2
  have hB := (sec_cont F hτ hm hn ha hb hc hd).add
    ((hk.comp hτ).continuousAt.mul (hu.mul hv))
  have hw : ContinuousAt (fun q => W (τ q) (m q)) p :=
    (h.cont _ (ht p) _).comp (f := fun q => (τ q,m q)) (hτ.prodMk hm).continuousAt
  exact hτ.continuousAt.prodMk (hz.prodMk
    (hB.max ((hw.mul hB).add (continuousAt_const.mul ho))))

theorem bad_compact (h : WindowData F.S a b o W U) (hk : Continuous k) (hb : b < 0) :
    IsCompact {s | s ∈ Icc a b ∧ Bad F W k U s} := by
  let Y := {p : ℝ × ℂ × ℝ | p.2.1 = 0 ∧ p.2.2 ≤ 0}
  have hy : IsClosed Y :=
    (isClosed_eq continuous_snd.fst continuous_const).inter
      (isClosed_le continuous_snd.snd continuous_const)
  have hc := ((readings_compact h hk hb).inter_right hy).image continuous_fst
  convert hc using 1
  ext s
  constructor
  · rintro ⟨hs,x,hx,u,v,hu,hv,hz,hg⟩
    exact ⟨reading F W k s x u v,⟨⟨s,hs,x,hx,u,v,hu,hv,rfl⟩,⟨hz,hg⟩⟩,rfl⟩
  rintro ⟨p,⟨⟨r,hr,x,hx,u,v,hu,hv,rfl⟩,hy'⟩,rfl⟩
  exact ⟨hr,x,hx,u,v,hu,hv,hy'.1,hy'.2⟩

end Isotropic

end Paper
end AncientKRF
end
