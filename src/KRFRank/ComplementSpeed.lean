import KRFRank.SpinAngle

/-! # Slow endpoint speeds add up to the fastest speed -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply



open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton


open DifferentialGeometry.Geometry.Operator



open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
variable [CompactSpace M] {a t : ℝ} {p : M} {hk : IsKahler G J}


variable [NeZero n] {x q : M} {r : ℝ} {h : StrictShrinker G J f}

theorem Weight.endpoint_signs {v : TangentSpace I₁ x} (hw : Weight G x v a)
    (hu : G.inner x v v = 1) (hs : gradientRicciSoliton G f 1)
    (hk : IsKahler G J) (hx : gradFun G f x = 0) :
    ((∀ y, f x ≤ f y) → 0 ≤ a) ∧ ((∀ y, f y ≤ f x) → a ≤ 0) := by
  let : NeZero (Module.finrank ℝ Eu) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  by_cases ha : a = 0
  · simp [ha]
  have hc : RiemannianMetricComplete G := by constructor; infer_instance
  have hd := hw.return_sign hu hc hs hx (abs_pos.mpr ha) rfl
    (fixed_mem (action_fixed hk hx (2*Real.pi/|a|)))
  constructor
  · intro hm
    have he := hd.1 (fun y _ => hm y)
    linarith only [he,abs_nonneg a]
  intro hm
  have he := hd.2 (fun y _ => hm y)
  linarith only [he,abs_nonneg a]

variable [ConnectedSpace M]

theorem FastSlice.complement (H : FastSlice h p q r) {v : TangentSpace I₁ p}
    (hu : G.inner p v v = 1) (hw : Weight G p v a) (ha : 0 < a) (har : a < r) :
    ∃ w : TangentSpace I₁ q, G.inner q w w = 1 ∧ Weight G q w (a-r) := by
  obtain ⟨b,w,hw₁,hw₂,hb⟩ :=
    hw.match_component hu h.positive h.soliton H.lower H.upper H.same
  have hn := (hw₂.endpoint_signs hw₁ h.soliton h.kahler H.upper).2 (fun y => (H.range y).2)
  have hl := (abs_le.mp (H.bound q w b (unit_nonzero hw₁) hw₂)).1
  have he : |b-a| = a-b := by
    rw [abs_of_neg (by linarith only [hn,ha] : b-a < 0),neg_sub]
  have hd : |b-a| < 2*r := by rw [he]; linarith only [hl,har]
  rcases small_turn H.pos hd hb with e|e
  · linarith only [e,ha,hn]
  rw [he] at e
  exact ⟨w,hw₁,by rwa [show a-r = b by linarith only [e]]⟩

theorem FastSlice.mixed (H : FastSlice h p q r) :
    ∃ a : ℝ, 0 < a ∧ a < r ∧
      (∃ u : TangentSpace I₁ p, G.inner p u u = 1 ∧ Weight G p u a) ∧
      ∃ v : TangentSpace I₁ q, G.inner q v v = 1 ∧ Weight G q v (a-r) := by
  obtain ⟨a,u,hu,hw,ha,hb⟩ := H.slower H.lower
  have hl := (hw.endpoint_signs hu h.soliton h.kahler H.lower).1 (fun y => (H.range y).1)
  rw [abs_of_nonneg hl] at ha hb
  exact ⟨a,ha,hb,⟨u,hu,hw⟩,H.complement hu hw ha hb⟩

end Soliton
end AncientKRF
end
