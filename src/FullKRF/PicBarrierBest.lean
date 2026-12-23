import FullKRF.PicBarrierScores

/-! # Attainment of the support function over all complex null planes at a point -/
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

def Supported (B : Quad) : Prop :=
  ∃ S : Set M, IsCompact S ∧ ∀ y ∉ S, ∀ p q : TangentSpace Iₙ y × TangentSpace Iₙ y,
    linear B p q = 0

def best (G : SmoothRiemannianMetric Iₙ M) (B : Quad) (x : M) : ℝ :=
  sSup (scores G {x} B 0)

variable {S : Set M}

omit [SigmaCompactSpace M] in
theorem zero_mem (G : SmoothRiemannianMetric Iₙ M) (B : Quad) (hx : x ∈ S)
    {φ : M → ℝ} (hφ : φ x = 0) : 0 ∈ scores G S B φ :=
  ⟨x,hx,0,0,sec_zero G x,(score_zero G B x).ge,by rw [hφ,score_zero,sub_zero]⟩

omit [SigmaCompactSpace M] [T2Space M] in
theorem outside (G : SmoothRiemannianMetric Iₙ M) (hz : linear B u v = 0) :
    score G B u v ≤ 0 := by
  rw [score,hz,zero_sub]
  exact neg_nonpos.mpr (add_nonneg (mag_nonneg _ _) (mag_nonneg _ _))

variable [NeZero n]
theorem attained (F : AncientFlow Iₙ M) (ht : t < 0) (B : Quad) (x : M) :
    ∃ u v : TangentSpace Iₙ x × TangentSpace Iₙ x, sec (F.S.metric t) u v = 0 ∧
      0 ≤ score (F.S.metric t) B u v ∧ score (F.S.metric t) B u v = best (F.S.metric t) B x := by
  have h₀ : 0 ∈ scores (F.S.metric t) {x} B 0 := zero_mem (F.S.metric t) B (mem_singleton x) rfl
  have hc := scores_compact F ht (isCompact_singleton (x := x)) B
    (φ := (0 : M → ℝ)) continuous_const
  obtain ⟨y,hy,p,q,hz,hp,he⟩ := hc.sSup_mem ⟨0,h₀⟩
  obtain rfl := mem_singleton_iff.mp hy
  exact ⟨p,q,hz,hp,(sub_zero _).symm.trans he⟩

theorem best_nonneg (F : AncientFlow Iₙ M) (ht : t < 0) (B : Quad) (x : M) :
    0 ≤ best (F.S.metric t) B x := by
  obtain ⟨_,_,_,hn,he⟩ := attained F ht B x
  exact hn.trans_eq he

theorem le_best (ht : t < 0) (B : Quad) (hz : sec (F.S.metric t) u v = 0) :
    score (F.S.metric t) B u v ≤ best (F.S.metric t) B x := by
  rcases le_total (score (F.S.metric t) B u v) 0 with h | h
  · exact h.trans (best_nonneg F ht B x)
  exact le_csSup (scores_compact F ht isCompact_singleton B continuous_const).bddAbove
    ⟨x,mem_singleton x,u,v,hz,h,sub_zero _⟩


theorem upper (F : AncientFlow Iₙ M) (ht : t < 0) (hB : Supported B) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ y : M, ∀ p q : TangentSpace Iₙ y × TangentSpace Iₙ y,
      sec (F.S.metric t) p q = 0 → score (F.S.metric t) B p q ≤ R := by
  obtain ⟨S,hS,hs⟩ := hB
  obtain ⟨R,hR⟩ := (scores_compact F ht hS B (φ := 0) continuous_const).bddAbove
  refine ⟨max R 0,le_max_right _ _,?_⟩
  intro y p q hz
  by_cases hy : y ∈ S
  · rcases le_total (score (F.S.metric t) B p q) 0 with h | h
    · exact h.trans (le_max_right _ _)
    exact (hR (show score (F.S.metric t) B p q ∈ scores (F.S.metric t) S B 0 from
      ⟨y,hy,p,q,hz,h,sub_zero _⟩)).trans (le_max_left _ _)
  exact (outside _ (hs y hy p q)).trans (le_max_right _ _)

theorem maximum (F : AncientFlow Iₙ M) (ht : t < 0) (hB : Supported B)
    {φ : M → ℝ} (hφ : Continuous φ) (hn : ∀ y, 0 ≤ φ y) (hx : φ x = 0) :
    ∃ y : M, ∃ p q : TangentSpace Iₙ y × TangentSpace Iₙ y,
      sec (F.S.metric t) p q = 0 ∧ 0 ≤ score (F.S.metric t) B p q - φ y ∧
      ∀ z : M, ∀ w v : TangentSpace Iₙ z × TangentSpace Iₙ z, sec (F.S.metric t) w v = 0 →
        score (F.S.metric t) B w v - φ z ≤ score (F.S.metric t) B p q - φ y := by
  obtain ⟨S,hS,hs⟩ := hB
  have h₀ := zero_mem (F.S.metric t) B (mem_insert x S) hx
  obtain ⟨m,⟨y,hy,u,v,hz,hp,rfl⟩,hm⟩ :=
    (scores_compact F ht (hS.insert x) B hφ).exists_isMaxOn ⟨0,h₀⟩ continuousOn_id
  have hh : 0 ≤ score (F.S.metric t) B u v - φ y := hm h₀
  refine ⟨y,u,v,hz,hh,?_⟩
  intro z w v' hw
  by_cases ha : z ∈ S
  · by_cases hb : 0 ≤ score (F.S.metric t) B w v'
    · exact hm (show score (F.S.metric t) B w v' - φ z ∈ scores (F.S.metric t) (insert x S) B φ
        from ⟨z,mem_insert_of_mem _ ha,w,v',hw,hb,rfl⟩)
    exact (sub_nonpos.mpr ((not_le.mp hb).le.trans (hn z))).trans hh
  exact (sub_nonpos.mpr ((outside _ (hs z ha w v')).trans (hn z))).trans hh

end Barrier

end Deform

end Isotropic

end Paper
end AncientKRF
end
