import FullKRF.PicComparisonCritical
import FullKRF.PicComparisonDirection

/-! # Horizontal contact applied to the Einstein curvature family -/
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

open CurvatureTrace Continuation
open DifferentialGeometry.Geometry.Metric
namespace Jacobi
local notation "EndX" => Tx →L[ℝ] Tx
local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "FEnd" => Eₙ →L[ℝ] Eₙ
variable {y z₀ : M} {P Q : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x}
    {A : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) y}
    {S : Set M} {X : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → SmoothField (𝓡 n) M}
    {L : ∀ y : M, TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y}

open Rigidity Einstein
namespace Comparison
variable {D : ∀ x : M, Rigidity.Operator (TangentSpace (𝓡 n) x)}

open Simons Simons.Reaction
open scoped RealInnerProductSpace
variable {P₀ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡 n) x} {c : ℝ}
local notation "e₀" => stdOrthonormalBasis ℝ Eₙ
local notation "soV" => generators (innerₗ Eₙ)
local notation "Curv" => Rigidity.Operator Eₙ

open TensorNorm DualSlice
namespace Reference
variable {C : Reference G}
local notation "Test" => Curv →L[ℝ] ℝ


open Harnack.Local
local notation "Frames" => (Fin rnk → Eₙ)
local notation "Idx" => Fin rnk
variable {Y : Type*} [TopologicalSpace Y]

open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.MetricTrace
open TensorNabla TensorNorm
local notation "B₄" => Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 4
local notation "InChart" => (M × Frames)

open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Geodesic.Equation
open Harnack.Jets
variable {γ : ℝ → M} {V : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) →
    ∀ s, TangentSpace (𝓡 n) (γ s)}
local notation "v₀" => mfderiv Iᵣ Iₙ γ 0 (1:ℝ)

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Calculus
open TensorNabla.Regularity
local notation "Words" => (Fin 4 → Idx)
local notation "Row" => (Words → ℝ)
local notation "Rows" => (Idx → Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 1)
local notation "Fn" => C^∞⟮Iₙ,M;ℝ⟯


open DifferentialGeometry.Geometry.Comparison.Variation
open Barrier
variable {B : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) →
    Tensor0SField (𝕜 := ℝ) (I := 𝓡 n) (M := M) (n := ∞) 1}
    {f : C^∞⟮𝓡 n,M;ℝ⟯} {k H : ℝ}

local notation "std" => Module.finBasis ℝ Curv
variable {p q : (Rigidity.Operator (EuclideanSpace ℝ (Fin n))) →L[ℝ] ℝ}
local notation "vec" P:max => (fun i => P (e₀ i))

local notation "Data" => (Curv × ℝ × ℝ × ℝ)
def snapshot (G : SmoothRiemannianMetric Iₙ M) (B : Rows) (f : Fn)
    (x : M) (v : Idx → TangentSpace Iₙ x) : Data :=
  (record (metricRm04 G) x v,probe B f x v,energy G B f x v,lap G B f x v)

variable [CompactSpace M] [NeZero n]

omit [SigmaCompactSpace M] [NeZero n] in
theorem snapshot_compact (C : Reference G) (B : Rows) (f : Fn) :
    IsCompact (C.observations (snapshot G B f)) :=
  C.observations_compact fun X => (observable_record (metricRm04 G) X).prodMk
    ((observable_probe B f X).prodMk ((observable_energy G B f X).prodMk (observable_lap G B f X)))

theorem snapshot_horizontal (C : Reference G) (hc : RiemannianMetricComplete G)
    (B : Rows) (f : Fn) (l : Test → ℝ) :
    DualSlice.Horizontal (C.observations (snapshot G B f)) Prod.fst (fun w => w.2.1)
      (fun w => w.2.2.1) (fun w => w.2.2.2) C.reaction (tests C.algebra e₀) C.model l := by
  rintro k hk H _ ⟨x,P,hP,rfl⟩ q _ hm
  simp only [snapshot,record_curvature hP.1]
  refine hP.estimate (B := B) (f := f) (H := H) hc q (l q) hk ?_
  intro y Q hQ
  have h := hm (snapshot G B f y (vec Q)) ⟨y,Q,hQ,rfl⟩
  simpa only [snapshot,record_curvature hP.1,record_curvature hQ.1] using h

theorem energy_contact (hc : RiemannianMetricComplete G)
    (B : Rows) (f : Fn) (p : Test) {v : Idx → Tx} (hz : C.ZeroAt x v q) :
    ∃ y : M, ∃ u r, C.ZeroAt y u r ∧ weight B p x v q - f x ≤ weight B p y u r - f y ∧
      energy G B f y u = 0 := by
  let K := C.observations (snapshot G B f)
  have hm (w : Data) (hw : w ∈ K) : cone (tests C.algebra e₀) w.1 := by
    obtain ⟨y,P,hP,rfl⟩ := hw
    simp only [snapshot,record_curvature hP.1]
    exact hP.mem
  have hn (w : Data) (hw : w ∈ K) : 0 ≤ w.2.2.1 := by
    obtain ⟨y,P,hP,rfl⟩ := hw
    change 0 ≤ energy G B f y (vec P)
    unfold energy
    exact Finset.sum_nonneg fun i _ => sq_nonneg (gradient G B f y (vec P) (P (e₀ i)))
  obtain ⟨⟨P,hP,rfl⟩,hq,h₀⟩ := hz
  obtain ⟨_,⟨y,Q,hQ,rfl⟩,r,hr,he,hl,hg⟩ :=
    C.order_unit.horizontal (field_smooth e₀ C.algebra C.rate) C.inward (C.snapshot_compact B f)
      continuous_fst hm continuous_snd.fst continuous_snd.snd.fst continuous_snd.snd.snd hn
      (penalty_cont std p) (direction_cont std p) (penalty_variation std p)
      (C.snapshot_horizontal hc B f (penalty std p))
      (z := snapshot G B f x (vec P)) ⟨x,P,hP,rfl⟩ hq h₀
  refine ⟨y,vec Q,r,⟨hQ.to_matches,hr,he⟩,?_,hg⟩
  simp only [snapshot,probe] at hl
  unfold weight pairing
  linarith only [hl]

theorem contact (C : Reference G) (hc : RiemannianMetricComplete G) : C.ContactProperty := by
  intro B f p x v q hz
  obtain ⟨y,u,r,hr,hl,he⟩ := energy_contact hc B f p hz
  exact ⟨y,u,r,hr,hl,hr.1.critical he⟩


end Reference

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
