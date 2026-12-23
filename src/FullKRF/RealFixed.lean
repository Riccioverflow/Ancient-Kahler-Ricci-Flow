import FullKRF.RealScalar
import FullKRF.RealDetect
import FullKRF.RealVisible

/-! # Nonflatness of every fixed-point blow-down under weak PIC₂
Adapted from H03 KRFPropagation.{Detect,Fixed}.
-/

noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace RealBackward
open scoped Eternal
set_option maxHeartbeats 1450000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {κ A : ℝ}
  {B : Train F κ} (c : Seed B)

open Propagation Harnack.Height

/-- The marks may range through an expanding ball in the later metric. -/
theorem visible [ConnectedSpace M] (h : Paper.WeakPIC2 F) (hi : F.IsTypeI)
    (hn : Paper.Nonflat F) :
    ∃ b < 0, ∃ x : M, ∃ A > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ T : ℝ in atTop,
    ∀ o : M, (Harnack.Height.radius F.S o b x)^2 ≤ T →
      ∃ y, Harnack.Height.radius F.S o (-T) y < A*Real.sqrt T ∧ δ ≤ T*F.S.scalar (-T) y := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  obtain ⟨b,hb,x,hr⟩ := h.positive_before hn
  obtain ⟨K,hk,k⟩ := cap_of_decay hi
  let L := speed (penalty (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) K) K 2
  have hl : 1 ≤ L := speed_ge (penalty_nn _ _) hk.le (by norm_num)
  have hL : 0 < L := zero_lt_one.trans_le hl
  refine ⟨b,hb,x,8*L+1,by positivity,1/(8*L^2),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (-b),
    eventually_ge_atTop (1/F.S.scalar b x)] with T h1 ht hR
  intro o hd
  exact RealPropagation.detect_real h.nonneg k hk hb hr (show L = _ from rfl) o h1 ht hd hR

/-- All the comparison regions cover a high point within a uniform distance
of the prescribed mark. No choice of favorable scales is required. -/
theorem local_nonflat (hi : F.IsTypeI) {a : ℝ} (ha : a ≤ 0) {x : M}
    (hx : metricRm04At (F.S.metric a) x ≠ 0) :
    ∃ b < 0, ∃ q : M, ∃ s > (0:ℝ), ∃ δ > (0:ℝ),
      (∀ᶠ i in atTop, (Harnack.Height.radius F.S (B.p i) b q)^2 ≤ B.T i) →
      ∃ y ∈ riemannianClosedBallOf ((limit c).metric (-1)) (space c).basepoint (2*s),
        δ ≤ (limit c).scalar (-1) y := by
  let _ : ConnectedSpace M := c.sourceConn
  obtain ⟨b,hb,q,s,hs,d,hd,u⟩ := visible B.sol.pic hi ⟨a,ha,x,hx⟩
  refine ⟨b,hb,q,s,hs,d/2,by positivity,fun hm => positive_in_limit c hs hd ?_⟩
  filter_upwards [B.large.eventually u,hm] with i hi hr
  obtain ⟨y,hy,hy'⟩ := hi (B.p i) hr
  refine ⟨y,Backward.change_radius (B.pos i) (B.p i) y hy,?_⟩
  rw [Train.term,F.dilate_scalar,zero_sub,mul_neg_one]
  exact hy'

theorem fixed_mark (hi : F.IsTypeI) {a : ℝ} (ha : a ≤ 0) {x : M}
    (hx : metricRm04At (F.S.metric a) x ≠ 0) (o : M) (ho : ∀ i, B.p i = o) :
    ∃ y, 0 < (limit c).scalar (-1) y ∧ metricRm04At ((limit c).metric (-1)) y ≠ 0 := by
  obtain ⟨b,_,q,s,_,d,hd,u⟩ := local_nonflat c hi ha hx
  obtain ⟨y,_,hy⟩ := u (by
    filter_upwards [B.large.eventually (eventually_ge_atTop ((Harnack.Height.radius F.S o b q)^2))]
      with i hh
    rw [ho i]
    exact hh)
  exact ⟨y,hd.trans_le hy, fun e =>
    (hd.trans_le hy).ne' (metricScalarAt_eq_zero_of_metricRm04At_eq_zero _ _ e)⟩

/-- Every fixed point, every divergent scale sequence, and every canonical seed
yield a nonflat limit. This concerns the metric on the limit, without yet
asserting a soliton equation. -/
theorem fixed_blowdown [ConnectedSpace M] (h : Paper.RealKappa F κ) (hi : F.IsTypeI)
    {a : ℝ} (ha : a ≤ 0) {x : M} (hx : metricRm04At (F.S.metric a) x ≠ 0)
    (o : M) {T : ℕ → ℝ} (hp : ∀ i, 0 < T i) (ht : Tendsto T atTop atTop) :
    ∃ d : Seed (train h hi hp ht (fun _ => o)), CompleteLimit d ∧
    ∃ y, 0 < (limit d).scalar (-1) y ∧ metricRm04At ((limit d).metric (-1)) y ≠ 0 := by
  obtain ⟨d,hd⟩ := blowdown h hi hp ht (fun _ => o)
  exact ⟨d,hd,fixed_mark d hi ha hx o (fun _ => rfl)⟩

end RealBackward
end AncientKRF
