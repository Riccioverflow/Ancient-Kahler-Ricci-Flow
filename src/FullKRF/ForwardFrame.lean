import FullKRF.ConeStates
import FullKRF.ConeDilation
import FullKRF.PicPrinciple
import FullKRF.RealPinch

/-! # Curvature profiles of a positive scalar curvature point in a Ricci frame -/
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

omit [SigmaCompactSpace M]
local notation "Idn" => Fin rnk
local notation "Rₓ" => metricScalarAt G x


structure Spectral (G : SmoothRiemannianMetric Iₙ M) (x : M) where
  E : Module.Basis Idn ℝ (TangentSpace Iₙ x)
  l : Idn → ℝ
  orth : ∀ i j, G.inner x (E i) (E j) = if i = j then 1 else 0
  eigen : ∀ i, ricEndoRaisedFib G x (E i) = l i • E i
  nonneg : ∀ i, 0 ≤ l i
  trace : tr l = metricScalarAt G x
  pos : 0 < metricScalarAt G x

theorem spectral (hn : RealPropagation.RicNonneg G x) (hp : 0 < Rₓ) : Nonempty (Spectral G x) := by
  obtain ⟨E,l,he,hl,hp',ht⟩ := hn.eigenframe
  exact ⟨⟨E,l,he,hl,hp',ht,hp⟩⟩

namespace Spectral
variable (A : Spectral G x)

include A in
def normalized : Profile Idn where
  R := dilate (Rₓ)⁻¹ (coordinates G A.E)
  l := (Rₓ)⁻¹ • A.l
  bianchi := dilate_bianchi _ _ (frame_bianchi A.E (Eternal.algebraic _ _))
  eins := dilate_ric _ _ _ (ric_coordinates A.orth A.eigen)
  trace := by rw [dilate_tr,A.trace,inv_mul_cancel₀ A.pos.ne']

theorem bound (hp : PIC2 (paperRm G x)) : A.normalized.Bounded (72 * (n:ℝ)^2) := by
  have ht := A.pos
  constructor
  · intro i j k l
    have hh := frame_bound A.orth (hp.norm_le x) _ _ (mass_unit i) (mass_unit k) j l
    rw [unit_real] at hh
    simp only [entries,normalized,dilate,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht)]
    rw [inv_mul_le_iff₀ ht]
    exact hh.trans_eq (by ring)
  intro i
  change (Rₓ)⁻¹ * A.l i ∈ Icc (0:ℝ) 1
  rw [mem_Icc,inv_mul_le_iff₀ ht,mul_one,← A.trace]
  exact ⟨mul_nonneg (inv_nonneg.mpr (A.trace.symm ▸ ht.le)) (A.nonneg i),
    Finset.single_le_sum (fun j _ => A.nonneg j) (Finset.mem_univ i)⟩

theorem plane (s : ℝ) {z w : Vec Idn} (h : Ortho z w) :
    A.normalized.plane s z w * Rₓ = pinch G s (lift A.E z) (lift A.E w) := by
  rw [pinch_lift A.orth A.eigen A.trace h,h.test,A.trace]
  simp only [Profile.plane,normalized,dilate_sec,dilate_diag,Complex.re_ofReal_mul]
  have ht := A.pos
  field_simp

theorem eigen_value (i : Idn) : A.normalized.l i * Rₓ = A.l i := by
  change ((Rₓ)⁻¹ * A.l i) * Rₓ = _
  rw [mul_comm _ (Rₓ),mul_inv_cancel_left₀ A.pos.ne']

theorem pinched (hp : Holds G s) (hf : floor G s) :
    (∀ z w, Ortho z w → 0 ≤ A.normalized.plane s z w) ∧ (∀ i, s ≤ A.normalized.l i) := by
  constructor
  · intro z w h
    apply nonneg_of_mul_nonneg_left _ A.pos
    rw [A.plane s h]
    exact hp x _ _ ((lift_balanced A.orth _ _).mpr h)
  intro i
  apply le_of_mul_le_mul_right _ A.pos
  rw [A.eigen_value]
  exact eigen_floor hf A.orth A.eigen i

theorem speed {z w : Vec Idn}
    (h : 0 ≤ source G 1 s (-s^2) (lift A.E z) (lift A.E w)) :
    A.normalized.speed s z w ≤ 0 := by
  have he : A.normalized.speed s z w =
      (Rₓ)⁻¹ ^ 2 * -source G 1 s (-s^2) (lift A.E z) (lift A.E w) := by
    simp only [Profile.speed,normalized,dilate_reaction,dilate_weighted,dilate_norm,
      Complex.re_ofReal_mul,source,value_reaction A.orth,con_lift A.orth A.eigen,
      norm_eigen A.orth A.eigen]
    ring
  rw [he]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (neg_nonpos.mpr h)

theorem drift (i : Idn)
    (h : 0 ≤ source G 0 (-1) (2*s) (A.E i,0) (A.E i,0)) :
    A.normalized.drift s i ≤ 0 := by
  have he : curvatureRicciContractionAt G x (vec2 0 0) = 0 := by
    have hv : vec2 (I := Iₙ) (x := x) 0 0 = 0 := by funext j; fin_cases j <;> rfl
    rw [hv]
    exact (curvatureRicciContractionAt G x).map_coord_zero 0 rfl
  simp only [source,con,he,add_zero,contraction_in_eigenframe G x A.E A.l A.orth A.eigen,
    norm_eigen A.orth A.eigen] at h
  have hh : (∑ j, A.l j * (coordinates G A.E).sec (unit i) (unit j)) ≤ s * tr (A.l^2) := by
    simp only [component]
    linarith only [h]
  have hh' := mul_le_mul_of_nonneg_left hh (sq_nonneg (Rₓ)⁻¹)
  rw [Profile.drift,sub_nonpos]
  simp only [normalized,dilate_sec,dilate_norm,Pi.smul_apply,smul_eq_mul]
  refine le_trans ?_ (hh'.trans_eq (by ring))
  rw [Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun j _ => by ring)

end Spectral
end Deform
end Isotropic

end Paper
end AncientKRF
end
