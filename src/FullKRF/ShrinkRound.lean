import FullKRF.ShrinkEinstein
import FullKRF.PicSpaceForm
import FullKRF.RealRadial
import FullKRF.RealFour

/-! # The strict PIC₂ case of the compact factor in Lemma 2.3 -/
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

open Isotropic Isotropic.Deform
namespace CompactShrink
variable (C : CompactShrink.{u} n)

theorem round_strict (hd : 3 ≤ n) (h : Strict C.g 0) (x : C.X)
    (a b c : TangentSpace (𝓡 n) x) :
    riemannOp (leviCivitaConnection C.g) x a b c =
      (1/(2*((n:ℝ)-1))) • (C.g.inner x b c • a - C.g.inner x a c • b) := by
  let : NeZero n := ⟨by omega⟩
  have hn (y : C.X) : RealPropagation.RicNonneg C.g y := (C.pic y).ricci y
  have ht (y : C.X) : metricScalarAt C.g y = (n:ℝ)/2 := by
    obtain ⟨E,_,he,_,_,_⟩ := (hn y).eigenframe
    rw [metricScalarAt_eq_sum_ricciTensor_orthonormal C.g E he]
    simp [C.einstein_strict (by omega) h,he]
    ring
  have hd' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hf := C.terminal_floor h
  have hb := (C.soliton.inward C.pic).round_floor (by omega) ht (by linarith) hn
    hf C.plane_range h
  have h₁ : (n:ℝ) ≠ 0 := by linarith
  have h₂ : (n:ℝ)-1 ≠ 0 := by linarith
  rw [show (n:ℝ)/2/n/((n:ℝ)-1) = 1/(2*((n:ℝ)-1)) by field_simp] at hb
  exact hb.operator hf (hn x) (by rw [ht]; field_simp) a b c

theorem symmetric_strict (hd : 3 ≤ n) (h : Strict C.g 0) : GlobalSymmetry C.g := by
  let : NeZero n := ⟨by omega⟩
  exact symmetry_of_radial C.soliton.complete
    (parallel_radial_of_space_form (C.round_strict hd h))

end CompactShrink

omit [SigmaCompactSpace M] [T2Space M] in
theorem ShrinkCover.classify_strict {f : C^∞⟮𝓡 n,M;ℝ⟯} (P : ShrinkCover G f)
    (h : Strict P.C.g 0) : ∃ Q : RealPresentation G, Q.k = P.k ∧ Centered Q f := by
  by_cases hd : P.k ≤ 3
  · exact P.classify_low hd
  let : NeZero P.k := ⟨by omega⟩
  have hs := P.C.symmetric_strict (by omega) h
  have he := P.C.einstein_strict (by omega) h
  exact ⟨P.toPresentation hs he,rfl,P.centered hs he⟩

end Paper
end AncientKRF
end
