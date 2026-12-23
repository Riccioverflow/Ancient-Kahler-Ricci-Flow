import FullKRF.ObcContinuity

/-! # Compactness of contact times for unit vectors in moving tangent spaces -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Paper.Orthogonal
open TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "Vx" => TangentSpace I x
local notation "j" => J x
variable {T : TangentSpace I x → TangentSpace I x → TangentSpace I x → TangentSpace I x → ℝ} {α δ : ℝ}


open Filter Set Harnack.Local
open scoped Topology
variable [I.Boundaryless] [T2Space M] [CompleteSpace E] [SigmaCompactSpace M]
  {F : AncientFlow I M} {o : M} {a b t : ℝ} {W : ℝ → M → ℝ} {U : Set M} {d : ℝ → ℝ}
local notation "gₜ" => F.S.metric t

def reading (F : AncientFlow I M) (J : TangentJ I M) (W : ℝ → M → ℝ) (d : ℝ → ℝ)
    (s : ℝ) (y : M) (u v : TangentSpace I y) : ℝ × ℝ × ℝ :=
  let g := F.S.metric s
  (s,g.inner y u u - g.inner y v v,
    gauge g J (W s y) (d s) (Real.sqrt 2 • u) (Real.sqrt 2 • v))

def Bad (F : AncientFlow I M) (J : TangentJ I M) (W : ℝ → M → ℝ) (d : ℝ → ℝ)
    (U : Set M) (s : ℝ) : Prop :=
  ∃ x ∈ U, ∃ u v : TangentSpace I x,
    (F.S.metric s).inner x u u = 1 ∧ (F.S.metric s).inner x v v = 1 ∧
    gauge (F.S.metric s) J (W s x) (d s) u v ≤ 0

theorem readings_compact (hk : F.Kahler J) (h : WindowData F.S a b o W U)
    (hd : Continuous d) (hb : b < 0) :
    IsCompact (pairRangeOver F U a b (reading F J W d)) := by
  apply pairRangeOver_compact F h.compact hb
  intro p τ m z w hτ hm ht hz hw
  have hn (q) := (ht q).le
  have he := (ip_cont F hτ hm hn hz hz).sub (ip_cont F hτ hm hn hw hw)
  exact hτ.continuousAt.prodMk (he.prodMk (gauge_cont hk h hd hτ hm ht
    (hz.smul continuousAt_const) (hw.smul continuousAt_const)))

theorem bad_compact (hk : F.Kahler J) (h : WindowData F.S a b o W U)
    (hd : Continuous d) (hb : b < 0) :
    IsCompact {s | s ∈ Icc a b ∧ Bad F J W d U s} := by
  let Y := {p : ℝ × ℝ × ℝ | p.2.1 = 0 ∧ p.2.2 ≤ 0}
  have hy : IsClosed Y :=
    (isClosed_eq continuous_snd.fst continuous_const).inter
      (isClosed_le continuous_snd.snd continuous_const)
  have hc := ((readings_compact hk h hd hb).inter_right hy).image continuous_fst
  convert hc using 1
  ext s
  have h₂ : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨hs,x,hx,u,v,hu,hv,hg⟩
    let r := (Real.sqrt 2)⁻¹
    have he : r^2 = 1/2 := by unfold r; rw [inv_pow,h₂,one_div]
    have hz : Real.sqrt 2 * r = 1 := mul_inv_cancel₀ (by positivity)
    refine ⟨reading F J W d s x (r • u) (r • v),⟨⟨s,hs,x,hx,_,_,?_,rfl⟩,?_⟩,rfl⟩
    · rw [weight,norm_scale,norm_scale,hu,hv,he]
      norm_num
    · simp only [Y,mem_ofPred_eq,reading,norm_scale,hu,hv,sub_self,smul_smul,hz,one_smul]
      exact ⟨trivial,hg⟩
  · rintro ⟨p,⟨⟨r,hr,x,hx,u,v,hw,rfl⟩,hy'⟩,rfl⟩
    change (F.S.metric r).inner x u u - (F.S.metric r).inner x v v = 0 ∧ _ at hy'
    unfold weight at hw
    change r ∈ Icc a b ∧ Bad F J W d U r
    refine ⟨hr,x,hx,Real.sqrt 2 • u,Real.sqrt 2 • v,?_,?_,hy'.2⟩
    · rw [norm_scale,h₂]; linarith only [hw,hy'.1]
    · rw [norm_scale,h₂]; linarith only [hw,hy'.1]

end AncientKRF.Paper.Orthogonal
end
