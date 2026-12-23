import FullKRF.PicBarrierRadius
import FullKRF.PicBarrierObserve

/-! # Compactness of every superlevel set for the exponential test -/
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

open Harnack
local notation "Obs" => PairData (SmoothField Iₙ M)

variable {S : Set M} [NeZero n]

def levels (F : AncientFlow Iₙ M) (S : Set M) (B : Quad) (f : Fn) (r a b L : ℝ) : Set Obs :=
  {p | ∃ t ∈ Icc a b, ∃ x ∈ S, ∃ u v : TangentSpace Iₙ x × TangentSpace Iₙ x,
    L ≤ test (F.S.metric t) B f u v ∧ observe F B f r t x u v = p}

theorem levels_compact (F : AncientFlow Iₙ M) (hS : IsCompact S)
    (B : Quad) (f : Fn) (r a L : ℝ) (hb : b < 0) :
    IsCompact (levels F S B f r a b L) := by
  obtain ⟨C,hC⟩ := uniform_size F hS B f a hb
  let D := C ^ 2 + C - L + 1
  have he : levels F S B f r a b L = diskData F S a b D (observe F B f r) ∩
      {p : Obs | L ≤ p.2.2.1} := by
    ext p
    constructor
    · rintro ⟨s,hs,y,hy,u,v,hl,rfl⟩
      obtain ⟨c,z,hc,hz,rfl⟩ := radial (F.S.metric s) u
      obtain ⟨d,w,hd,hw,rfl⟩ := radial (F.S.metric s) v
      have hr := scale_bound hz hw hc hd (hC s hs y hy z w hz hw) hl
      exact ⟨⟨s,hs,y,hy,c,⟨hc,hr.1⟩,d,⟨hd,hr.2⟩,z,w,hz,hw,rfl⟩,hl⟩
    rintro ⟨⟨s,hs,y,hy,c,_,d,_,z,w,_,_,rfl⟩,hl⟩
    exact ⟨s,hs,y,hy,c • z,d • w,hl,rfl⟩
  rw [he]
  exact (observe_compact F hS B f D r a hb).inter_right
    (isClosed_le continuous_const continuous_snd.snd.fst)

end Barrier

end Deform

end Isotropic

end Paper
end AncientKRF
end
