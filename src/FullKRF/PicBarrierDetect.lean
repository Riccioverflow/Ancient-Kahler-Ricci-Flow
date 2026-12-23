import FullKRF.PicBarrierBest

/-! # Exact detection of null pairs by completing four squares -/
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

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Calculus
open Harnack.Jets Harnack.Local
open TensorNabla TensorNabla.Regularity
local notation "TF₁" => Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 1
local notation "Quad" => Fin 4 → Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 1
local notation "Fn" => C^∞⟮Iₙ,M;ℝ⟯
namespace Barrier

variable {B : Fin 4 → Tensor0SField (𝕜 := ℝ) (I := 𝓡 n) (M := M) (n := ∞) 1}
    {f : C^∞⟮𝓡 n,M;ℝ⟯} {K N C r ε a : ℝ}

def parts (u v : Cx) : Fin 4 → Tx := ![u.1,u.2,v.1,v.2]

def Represents (G : SmoothRiemannianMetric Iₙ M) (B : Quad) (u v : Cx) : Prop :=
  ∀ i w, readOne (B i) x w = 2 * G.inner x (parts u v i) w

omit [SigmaCompactSpace M] [T2Space M] in
theorem score_eq (G : SmoothRiemannianMetric Iₙ M) (B : Quad) (u v : Cx) :
    score G B u v = (∑ i, readOne (B i) x (parts u v i)) - (mag G u + mag G v) := by
  rw [score,linear,Fin.sum_univ_four]
  rfl

omit [SigmaCompactSpace M] [T2Space M] in
theorem norm_nonneg' (G : SmoothRiemannianMetric Iₙ M) (w : Tx) : 0 ≤ G.inner x w w := by
  by_cases hw : w = 0
  · simp [hw]
  exact (G.pos x w hw).le

omit [SigmaCompactSpace M] [T2Space M] in
theorem vanish_mag (hu : mag G u ≤ 0) : u = 0 := by
  have h (a b : Tx) (ha : G.inner x a a + G.inner x b b ≤ 0) : a = 0 := by
    by_contra hn
    linarith only [ha,G.pos x a hn,norm_nonneg' G b]
  exact Prod.ext (h _ _ hu) (h _ _ (by rw [add_comm]; exact hu))

omit [SigmaCompactSpace M] [T2Space M] in
theorem Represents.square (h : Represents G B u v) (p q : Cx) :
    score G B p q = mag G u + mag G v - (mag G (p-u) + mag G (q-v)) := by
  rw [score,linear,h,h,h,h]
  change 2 * G.inner x u.1 p.1 + 2 * G.inner x u.2 p.2 +
    2 * G.inner x v.1 q.1 + 2 * G.inner x v.2 q.2 - _ = _
  simp only [mag,Prod.fst_sub,Prod.snd_sub,map_sub,sub_apply,G.symm x p.1 u.1,
    G.symm x p.2 u.2,G.symm x q.1 v.1,G.symm x q.2 v.2]
  ring

variable [NeZero n]
theorem Represents.bound (ht : t < 0) (h : Represents (gₜ) B u v) :
    best (gₜ) B x ≤ mag (gₜ) u + mag (gₜ) v := by
  obtain ⟨p,q,_,_,he⟩ := attained F ht B x
  rw [← he,h.square]
  exact sub_le_self _ (add_nonneg (mag_nonneg _ _) (mag_nonneg _ _))

theorem Represents.detect (ht : t < 0) (h : Represents (gₜ) B u v) :
    sec (gₜ) u v = 0 ↔ mag (gₜ) u + mag (gₜ) v ≤ best (gₜ) B x := by
  constructor
  · intro hz
    have he := le_best ht B hz
    rw [h.square,sub_self,sub_self] at he
    simpa [mag] using he
  intro hl
  obtain ⟨p,q,hz,_,he⟩ := attained F ht B x
  rw [h.square] at he
  have hu := vanish_mag (G := gₜ) (u := p-u) (by linarith only [hl,he,mag_nonneg (gₜ) (q-v)])
  have hv := vanish_mag (G := gₜ) (u := q-v) (by linarith only [hl,he,mag_nonneg (gₜ) (p-u)])
  rwa [← sub_eq_zero.mp hu,← sub_eq_zero.mp hv]

end Barrier

end Deform

end Isotropic

end Paper
end AncientKRF
end
