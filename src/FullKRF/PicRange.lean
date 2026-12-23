import FullKRF.PicParam

/-! # Compactness for pairs of independently normalized complex vectors -/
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

open Harnack.Local
local notation "Iₙ" => (𝓡 n)
local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
local notation "Bₙ" => (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
variable {a : ℝ} {K : Set M} {Y : Type*} [TopologicalSpace Y]

def dataOver (F : AncientFlow Iₙ M) (K : Set M) (a b : ℝ)
    (H : ℝ → (y : M) → (TangentSpace Iₙ y × TangentSpace Iₙ y) →
      (TangentSpace Iₙ y × TangentSpace Iₙ y) → Y) : Set Y :=
  {r | ∃ t ∈ Icc a b, ∃ y ∈ K, r ∈ sphereData (F.S.metric t) y (H t y)}

theorem data_compact (F : AncientFlow Iₙ M) (hK : IsCompact K) (hb : b < 0)
    (H : ℝ → (y : M) → (TangentSpace Iₙ y × TangentSpace Iₙ y) →
      (TangentSpace Iₙ y × TangentSpace Iₙ y) → Y)
    (hc : ∀ (p : (Icc a b × (K : Type _)) × Bₙ × Bₙ)
        (τ : (Icc a b × (K : Type _)) × Bₙ × Bₙ → ℝ)
        (m : (Icc a b × (K : Type _)) × Bₙ × Bₙ → M) (A B C D : ∀ q, TangentSpace Iₙ (m q)),
      Continuous τ → Continuous m → (∀ q, τ q < 0) →
      Slot Iₙ p m A → Slot Iₙ p m B → Slot Iₙ p m C → Slot Iₙ p m D →
      ContinuousAt (fun q => H (τ q) (m q) (A q,B q) (C q,D q)) p) :
    IsCompact (dataOver F K a b H) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let P := Icc a b × (K : Type _)
  let R (q : P) := sphereData (F.S.metric q.1.val) q.2.val (H q.1.val q.2.val)
  have he : dataOver F K a b H = ⋃ q, R q := by
    ext r
    constructor
    · rintro ⟨s,hs,x,hx,h⟩
      exact mem_iUnion.mpr ⟨(⟨s,hs⟩,⟨x,hx⟩),h⟩
    intro hy
    obtain ⟨⟨⟨s,hs⟩,⟨x,hx⟩⟩,h⟩ := mem_iUnion.mp hy
    exact ⟨s,hs,x,hx,h⟩
  rw [he]
  have hS := isCompact_sphere (0 : Bₙ) 1
  refine compact_parametric_range (hS.prod hS) R ?_
  intro p
  obtain ⟨L,hL⟩ := basis_near (F.S.metric 0) p.2.val
  let X := P × Bₙ × Bₙ
  let τ (r : X) := r.1.1.val
  let m (r : X) := r.1.2.val
  let V (r : X) := frameVec (F.S.metric (τ r)) (basisMap L (m r))
  have ha : Continuous τ := continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hm : Continuous m := continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have ht (r : X) : τ r < 0 := lt_of_le_of_lt r.1.1.property.2 hb
  refine ⟨fun r => H (τ r) (m r) (V r r.2.1) (V r r.2.2),?_⟩
  filter_upwards [((continuous_subtype_val.comp continuous_snd).continuousAt (x := p)).eventually hL] with q hq
  refine ⟨sphere_param _ (basisMap L q.2.val) hq _,?_⟩
  intro z hz
  have aux (w : X → Bₙ) (hw : Continuous w) (hs : w (q,z) ∈ Metric.sphere 0 1) :
      Slot Iₙ (q,z) m (fun r => (V r (w r)).1) ∧
      Slot Iₙ (q,z) m (fun r => (V r (w r)).2) := by
    exact unit_slots ha hm (fun r => (ht r).le)
      (basis_slot L m hw.fst.continuousAt) (basis_slot L m hw.snd.continuousAt)
      (weight_frame_pos _ q.2.val (L := basisMap L q.2.val) hq.1 hs)
  obtain ⟨h₁,h₂⟩ := aux _ continuous_snd.fst hz.1
  obtain ⟨h₃,h₄⟩ := aux _ continuous_snd.snd hz.2
  exact hc (q,z) τ m _ _ _ _ ha hm ht h₁ h₂ h₃ h₄

end Isotropic

end Paper
end AncientKRF
end
