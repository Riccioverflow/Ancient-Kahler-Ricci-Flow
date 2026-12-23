import FullKRF.PicBarrierRadius
import FullKRF.PicContinuity

/-! # Compact sets of support values with continuous base penalties -/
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
variable {S : Set M} [NeZero n]

def score (G : SmoothRiemannianMetric Iₙ M) (B : Quad) (u v : Cx) : ℝ :=
  linear B u v - (mag G u + mag G v)

omit [SigmaCompactSpace M] [NeZero n] [T2Space M] in
theorem score_zero (G : SmoothRiemannianMetric Iₙ M) (B : Quad) (x : M) :
    score G B (x := x) 0 0 = 0 := by
  simp [score,linear,mag]

omit [SigmaCompactSpace M] [NeZero n] in
theorem sec_zero (G : SmoothRiemannianMetric Iₙ M) (x : M) :
    sec G (x := x) 0 0 = 0 := by
  have hh := sec_scale G (x := x) 0 0 0 0
  simpa using hh

theorem radial_bound (F : AncientFlow Iₙ M) (ht : t < 0) (hS : IsCompact S) (B : Quad) :
    ∃ L : ℝ, ∀ x ∈ S, ∀ u v : TangentSpace Iₙ x × TangentSpace Iₙ x,
      0 ≤ score (F.S.metric t) B u v →
        ∃ c ∈ Icc 0 L, ∃ d ∈ Icc 0 L, ∃ z w : TangentSpace Iₙ x × TangentSpace Iₙ x,
        mag (F.S.metric t) z = 1 ∧ mag (F.S.metric t) w = 1 ∧ c • z = u ∧ d • w = v := by
  obtain ⟨C,hC⟩ := uniform_size F hS B 0 t ht
  refine ⟨C ^ 2+C-0+1,?_⟩
  intro x hx u v hsc
  obtain ⟨c,z,hc,hz,rfl⟩ := radial (F.S.metric t) u
  obtain ⟨d,w,hd,hw,rfl⟩ := radial (F.S.metric t) v
  have hh := scale_bound hz hw hc hd (hC t ⟨le_rfl,le_rfl⟩ x hx z w hz hw)
    (A := 0) (by simpa [test,score] using hsc)
  exact ⟨c,⟨hc,hh.1⟩,d,⟨hd,hh.2⟩,z,w,hz,hw,rfl,rfl⟩

def scores (G : SmoothRiemannianMetric Iₙ M) (S : Set M) (B : Quad) (φ : M → ℝ) : Set ℝ :=
  {z | ∃ y ∈ S, ∃ p q : TangentSpace Iₙ y × TangentSpace Iₙ y,
    sec G p q = 0 ∧ 0 ≤ score G B p q ∧ score G B p q - φ y = z}

theorem scores_compact (F : AncientFlow Iₙ M) (ht : t < 0) (hS : IsCompact S)
    (B : Quad) {φ : M → ℝ} (hφ : Continuous φ) :
    IsCompact (scores (F.S.metric t) S B φ) := by
  obtain ⟨L,hL⟩ := radial_bound F ht hS B
  let H := fun (s : ℝ) (y : M) (u v : TangentSpace Iₙ y × TangentSpace Iₙ y) =>
    (sec (F.S.metric s) u v,score (F.S.metric s) B u v,φ y)
  let A := diskData F S t t L H
  have hc : IsCompact A := by
    apply disk_compact F hS ht
    intro p τ m U V W Z hτ hm hs hU hV hW hZ
    have hle (q) := (hs q).le
    have hR := sec_cont F hτ hm hle hU hV hW hZ
    have hB := (((read_cont (B 0) hm hU).add (read_cont (B 1) hm hV)).add
      (read_cont (B 2) hm hW)).add (read_cont (B 3) hm hZ)
    have hG := ((ip_cont F hτ hm hle hU hU).add (ip_cont F hτ hm hle hV hV)).add
      ((ip_cont F hτ hm hle hW hW).add (ip_cont F hτ hm hle hZ hZ))
    exact hR.prodMk ((hB.sub hG).prodMk (hφ.comp hm).continuousAt)
  let D := {p : ℝ × ℝ × ℝ | p.1 = 0 ∧ 0 ≤ p.2.1}
  have hD : IsClosed D := (isClosed_eq continuous_fst continuous_const).inter
    (isClosed_le continuous_const continuous_snd.fst)
  have he : scores (F.S.metric t) S B φ = (fun p => p.2.1 - p.2.2) '' (A ∩ D) := by
    ext z
    constructor
    · rintro ⟨y,hy,p,q,hz,hp,rfl⟩
      obtain ⟨c,hc,d,hd,u,v,hu,hv,rfl,rfl⟩ := hL y hy p q hp
      exact ⟨H t y (c • u) (d • v),⟨⟨t,⟨le_rfl,le_rfl⟩,y,hy,c,hc,d,hd,u,v,hu,hv,rfl⟩,
        hz,hp⟩,rfl⟩
    rintro ⟨_,⟨⟨s,hs,y,hy,c,_,d,_,u,v,_,_,rfl⟩,hz,hp⟩,rfl⟩
    obtain rfl := hs.1.antisymm hs.2
    exact ⟨y,hy,c • u,d • v,hz,hp,rfl⟩
  rw [he]
  exact (hc.inter_right hD).image (continuous_snd.fst.sub continuous_snd.snd)

end Barrier

end Deform

end Isotropic

end Paper
end AncientKRF
end
