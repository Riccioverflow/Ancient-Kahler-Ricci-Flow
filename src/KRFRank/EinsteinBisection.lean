import KRFRank.EinsteinMaximum
import KRFRank.MaxNull
import KRFRank.HolParallel

/-! # Rigidity from one maximizing line on a positive Kähler–Einstein slice -/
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

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

theorem Einstein.hol_rigid_of_one_line (he : Einstein g l) (hl : 0 < l)
    (hc : RiemannianMetricComplete g) (h : MaxLine g J u c)
    (hm : ∀ y : M, ∀ z, g.inner y z z = 1 → bisec (paperRm g y) (J y) z z ≤ c)
    (hp : ∀ w, g.inner x u w = 0 → g.inner x (J x u) w = 0 →
      bisec (paperRm g x) (J x) u w = 0 → w = 0) :
    c * ((Rk:ℝ)+2) = 4*l ∧ ConstantHol g J c := by
  obtain ⟨h₁,h₂⟩ := he.max_conditions hl hc h hm
  have ht := h.trace_of_no_null h₁ h₂ hp
  rw [he x,h.unit,mul_one] at ht
  exact ⟨ht,he.hol_upper_rigid h.kahler ht.le hm⟩

theorem Einstein.null_of_nonparallel (he : Einstein g l) (hl : 0 < l)
    (hc : RiemannianMetricComplete g) (h : MaxLine g J u c)
    (hm : ∀ y : M, ∀ z, g.inner y z z = 1 → bisec (paperRm g y) (J y) z z ≤ c)
    (hn : ¬ ∀ y, metricNabla0S g (metricRm04 g) y = 0) :
    ∃ v, g.inner x v v = 1 ∧ g.inner x u v = 0 ∧ g.inner x (J x u) v = 0 ∧
      bisec (paperRm g x) (J x) u v = 0 := by
  by_contra hno
  apply hn
  suffices hp : ∀ w, g.inner x u w = 0 → g.inner x (J x u) w = 0 →
      bisec (paperRm g x) (J x) u w = 0 → w = 0 from
    (he.hol_rigid_of_one_line hl hc h hm hp).2.parallel h.kahler hc
  intro w ho hj hw
  by_contra hne
  obtain ⟨a,_,ha⟩ := unit_scale hne g
  refine hno ⟨a • w,ha,by simp [ho],by simp [hj],?_⟩
  have k := h.kahler.identities x
  rw [k.b_symm,k.bisec_smul (paperRm_smul g x),k.b_symm w u,hw,mul_zero]

def PositiveOrthogonalBK (g : SmoothRiemannianMetric I M) (J : TangentJ I M) : Prop :=
  ∀ x : M, ∀ a b, g.inner x a a = 1 → g.inner x b b = 1 →
    g.inner x a b = 0 → g.inner x (J x a) b = 0 → 0 < bisec (paperRm g x) (J x) a b

variable {F : AncientFlow I M}

theorem Einstein.hol_constant_general [CompactSpace M] [Nonempty M] {t : ℝ} (ht : t ≤ 0)
    (he : Einstein (F.S.metric t) l) (hl : 0 < l) (hk : F.Kahler J)
    (hb : F.HasBK J) (hp : PositiveOrthogonalBK (F.S.metric t) J) :
    ConstantHol (F.S.metric t) J (4*l / ((Rk:ℝ)+2)) := by
  obtain ⟨x,u,hu,hm⟩ := hol_max_general hk ht
  let c := bisec (paperRm (F.S.metric t) x) (J x) u u
  have h : MaxLine (F.S.metric t) J u c :=
    ⟨hk t ht,(complexBK_iff ((hk t ht).identities x)).mp (hb t ht x),hu,rfl,hm x⟩
  have h₀ (w) (ho : (F.S.metric t).inner x u w = 0) (hj : (F.S.metric t).inner x (J x u) w = 0)
      (hw : bisec (paperRm (F.S.metric t) x) (J x) u w = 0) : w = 0 := by
    by_contra hn
    obtain ⟨a,_,ha⟩ := unit_scale hn (F.S.metric t)
    have hh := hp x u _ hu ha (by simp [ho]) (by simp [hj])
    have k := h.kahler.identities x
    rw [k.b_symm,k.bisec_smul (paperRm_smul _ _),k.b_symm w u,hw,mul_zero] at hh
    exact lt_irrefl _ hh
  obtain ⟨ht',hc⟩ := he.hol_rigid_of_one_line hl (F.complete _ ht) h hm h₀
  rwa [← ht',mul_div_cancel_right₀ _ (by positivity : (Rk:ℝ)+2 ≠ 0)]


end AncientKRF.TwoPlanes
end
