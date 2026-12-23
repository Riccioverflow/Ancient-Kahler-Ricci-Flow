import FullKRF.PicPrinciple

/-! # Improving the least Ricci to scalar curvature ratio at a contact -/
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
variable {r : ℝ}

theorem floor.rho_bound (h : floor G r) (a : Cx) (ha : mag G a = 1) :
    r * metricScalarAt G x ≤ rho G a := by
  have hh := add_le_add (h x a.1) (h x a.2)
  rw [← mul_add,show G.inner x a.1 a.1 + G.inner x a.2 a.2 = 1 from ha,mul_one] at hh
  exact hh

theorem Contact.at_eigen (hi : Contact G unitPair 0 (-1) (2*r)) (hr : floor G r) (a : Tx)
    (ha : G.inner x a a = 1) (hz : ricciTensor G x a a = r * metricScalarAt G x) :
    curvatureRicciContractionAt G x (vec2 a a) ≤ r * normSq0S G x 2 (metricRicciAt G x) := by
  let P := fun (b c : ℝ) (_ : ℂ) => b = 1 ∧ c = 1
  have hs : supports P G 0 (-1) (2*r) := by
    intro y u v hu
    unfold upper
    linarith only [hr.rho_bound u hu.1,hr.rho_bound v hu.2]
  have hm : mag G (a,0) = 1 := by simp [mag,ha]
  have hu : upper G 0 (-1) (2*r) (a,0) (a,0) = 0 := by
    simp [upper,rho,hz]
    ring
  have hh := hi hs x (a,0) (a,0) ⟨hm,hm⟩ hu
  have he : curvatureRicciContractionAt G x (vec2 0 0) = 0 := by
    have hv : vec2 (I := Iₙ) (x := x) 0 0 = 0 := by funext i; fin_cases i <;> rfl
    rw [hv]
    exact (curvatureRicciContractionAt G x).map_coord_zero 0 rfl
  simp only [source,con,he,add_zero] at hh
  linarith only [hh]

theorem Contact.raise (hi : Contact G unitPair 0 (-1) (2*r)) (hp : Holds G s) (hr : floor G r)
    (hs : (n:ℝ)*s < 1) (ht : 0 < metricScalarAt G x) (hn : RealPropagation.RicNonneg G x)
    (a : Tx) (ha : G.inner x a a = 1) (hz : ricciTensor G x a a = r * metricScalarAt G x) :
    s ≤ r := by
  obtain ⟨E,l,he,hl,_,hT⟩ := hn.eigenframe
  have hx : ∃ i, l i = r * metricScalarAt G x := by
    by_contra! hh
    let p i := G.inner x (E i) a
    have hp' : ∑ i, p i • E i = a := orth_coordinates E he a
    have hv : ∃ i, p i ≠ 0 := by
      by_contra! hv
      simp [hv] at hp'
      rw [← hp'] at ha
      simp at ha
    obtain ⟨i,hi'⟩ := hv
    have hl' (j) := (eigen_floor hr he hl j).lt_of_ne (Ne.symm (hh j))
    have hc : r * metricScalarAt G x * G.inner x a a < ricciTensor G x a a := by
      rw [← hp',inner_sum he,ric_sum he hl,Finset.mul_sum]
      apply Finset.sum_lt_sum
      · intro j _
        rw [mul_assoc (l j)]
        exact mul_le_mul_of_nonneg_right (hl' j).le (mul_self_nonneg _)
      exact ⟨i,Finset.mem_univ _,by rw [mul_assoc (l i)]; exact mul_lt_mul_of_pos_right (hl' i) (mul_self_pos.mpr hi')⟩
    rw [ha,mul_one,hz] at hc
    exact lt_irrefl _ hc
  obtain ⟨i,hz'⟩ := hx
  exact improve_eigen he hl hT hs ht hp hr i hz'
    (hi.at_eigen hr (E i) (by simp [he]) (by simp [eigen_ric he hl,hz']))

theorem Inward.at_eigen (hi : Inward G) (hr : floor G r) (a : Tx)
    (ha : G.inner x a a = 1) (hz : ricciTensor G x a a = r * metricScalarAt G x) :
    curvatureRicciContractionAt G x (vec2 a a) ≤ r * normSq0S G x 2 (metricRicciAt G x) :=
  Contact.at_eigen (hi unitPair 0 (-1) (2*r)) hr a ha hz

theorem Inward.raise (hi : Inward G) (hp : Holds G s) (hr : floor G r)
    (hs : (n:ℝ)*s < 1) (ht : 0 < metricScalarAt G x) (hn : RealPropagation.RicNonneg G x)
    (a : Tx) (ha : G.inner x a a = 1) (hz : ricciTensor G x a a = r * metricScalarAt G x) :
    s ≤ r :=
  Contact.raise (hi unitPair 0 (-1) (2*r)) hp hr hs ht hn a ha hz

end Deform

end Isotropic

end Paper
end AncientKRF
end
