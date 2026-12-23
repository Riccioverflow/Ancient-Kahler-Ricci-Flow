import KRFRank.EinsteinScale
import KRFRank.HolFrame
import KRFRank.HolRange
import KRFRank.HolLaplacian

/-! # Rigidity of an Einstein Kähler surface with positive orthogonal bisectional curvature -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 2300000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open Filter Set DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open scoped Topology
variable [SigmaCompactSpace M] {l : ℝ}

variable [NeZero (Module.finrank ℝ E)]

theorem Einstein.max_bound (he : Einstein g l) (hk : IsKahler g J)
    (hd : Module.finrank ℝ E = 4) (hc : RiemannianMetricComplete g) (hl : 0 < l)
    (hu : g.inner x u u = 1) (hv : Adapted g J x ![u,J x u,v,J x v])
    (hb : 0 < bisec (paperRm g x) (J x) u v)
    (hm : ∀ y : M, ∀ z, g.inner y z z = 1 →
      bisec (paperRm g y) (J y) z z ≤ bisec (paperRm g x) (J x) u u) :
    bisec (paperRm g x) (J x) u u ≤ 2*l/3 := by
  let a := bisec (paperRm g x) (J x) u u
  let b := bisec (paperRm g x) (J x) u v
  have heq : l = a+b := by
    have hr := hv.ricci_lines hk hd u
    rw [he x,hu,mul_one] at hr
    exact hr
  have hq := hol_max_reaction hk hd hv (hm x)
  have hp := hol_lap hk hc hu rfl hm
  have hs := he.static hl x (vec4 u (J x u) u (J x u))
  have hr : metricRm04 g x (vec4 u (J x u) u (J x u)) = -a := by
    simp only [a,bisec,paperRm,metricRm04StandardAt_apply,neg_neg,metricRm04_apply]
  rw [hol_drift hk hu rfl (hm x),he x,hu,mul_one,hr] at hs
  have ht : l*a ≤ a^2 + 2*b^2 := by
    unfold a b at *
    linarith only [hp,hs,hq]
  have hle : a ≤ 2*b := by
    apply le_of_mul_le_mul_right _ (show 0 < b from hb)
    rw [heq] at ht
    linarith only [ht]
  change a ≤ _
  linarith only [hle,heq]

omit [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem hol_average_bound (hk : IsKahler g J) {c : ℝ}
    (hu : g.inner x u u = 1) (hv : g.inner x v v = 1) (ho : g.inner x u v = 0)
    (hm : ∀ z, g.inner x z z = 1 → bisec (paperRm g x) (J x) z z ≤ c) :
    bisec (paperRm g x) (J x) (u+v) (u+v) +
      bisec (paperRm g x) (J x) (u-v) (u-v) ≤ 8*c := by
  have h₁ := hol_homogeneous hk hm (u+(1:ℝ) • v)
  have h₂ := hol_homogeneous hk hm (u+(-1:ℝ) • v)
  rw [pencil_norm hu hv ho,one_smul] at h₁
  rw [pencil_norm hu hv ho,neg_one_smul,← sub_eq_add_neg] at h₂
  linarith only [h₁,h₂]

omit [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
theorem Einstein.hol_of_bound (he : Einstein g l) (hk : IsKahler g J)
    (hd : Module.finrank ℝ E = 4)
    (hm : ∀ z, g.inner x z z = 1 → bisec (paperRm g x) (J x) z z ≤ 2*l/3)
    (hu : g.inner x u u = 1) : bisec (paperRm g x) (J x) u u = 2*l/3 := by
  obtain ⟨v,hv⟩ := extend_unit hk hd hu
  have hv' : g.inner x v v = 1 := by simpa using hv.orth 2 2
  have h₁ : g.inner x u v = 0 := by simpa using hv.orth 0 2
  have h₂ : g.inner x u (J x v) = 0 := by simpa using hv.orth 0 3
  have h₃ := hol_average_bound hk hu hv' h₁ hm
  have h₄ := hol_average_bound hk hu ((hk.orthogonal x v v).trans hv') h₂ hm
  have hr (z) : ricciTensor g x z z =
      bisec (paperRm g x) (J x) z u + bisec (paperRm g x) (J x) z v :=
    hv.ricci_lines hk hd z
  have h₅ := hr u
  have h₆ := hr v
  rw [he x,hu,mul_one] at h₅
  rw [he x,hv',mul_one,(hk.identities x).b_symm v u] at h₆
  exact (hm u hu).antisymm (by
    linarith only [h₃,h₄,h₅,h₆,(hk.identities x).hol_average u v])

variable {F : AncientFlow I M}

theorem Einstein.hol_constant [CompactSpace M] [Nonempty M] {t : ℝ} (ht : t ≤ 0)
    (he : Einstein (F.S.metric t) l) (hk : F.Kahler J)
    (hd : Module.finrank ℝ E = 4) (hl : 0 < l)
    (hb : ∀ y : M, ∀ a b, Adapted (F.S.metric t) J y ![a,J y a,b,J y b] →
      0 < bisec (paperRm (F.S.metric t) y) (J y) a b) :
    ∀ y : M, ∀ z, (F.S.metric t).inner y z z = 1 →
      bisec (paperRm (F.S.metric t) y) (J y) z z = 2*l/3 := by
  obtain ⟨p,a,ha,hm⟩ := hol_max hk ht hd
  obtain ⟨b,hb'⟩ := extend_unit (hk t ht) hd ha
  have hc := he.max_bound (hk t ht) hd (F.complete _ ht) hl ha hb' (hb _ _ _ hb') hm
  exact fun y _ hz => he.hol_of_bound (hk t ht) hd (fun z h => (hm y z h).trans hc) hz

end AncientKRF.TwoPlanes
end
