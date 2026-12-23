import FullKRF.PicBarrierContinuity
import FullKRF.PicBarrierDisk
import FullKRF.PicScale

/-! # Uniform bounds for the radii in superlevel sets of the quadratic tests -/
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

def size (B : Quad) (f : Fn) (u v : Cx) : ℝ :=
  |readOne (B 0) x u.1 + readOne (B 1) x u.2| +
    |readOne (B 2) x v.1 + readOne (B 3) x v.2| + |f x|

theorem uniform_size {S : Set M} (F : AncientFlow Iₙ M) (hS : IsCompact S)
    (B : Quad) (f : Fn) (a : ℝ) (hb : b < 0) :
    ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ y ∈ S, ∀ u v : TangentSpace Iₙ y × TangentSpace Iₙ y,
      mag (F.S.metric t) u = 1 → mag (F.S.metric t) v = 1 → size B f u v ≤ C := by
  let Z := fun (_ : ℝ) (y : M) (u v : TangentSpace Iₙ y × TangentSpace Iₙ y) => size B f u v
  have hc : IsCompact (dataOver F S a b Z) := by
    apply data_compact F hS hb
    intro p τ m U V W Y _ hm _ hU hV hW hY
    exact (((read_cont (B 0) hm hU).add (read_cont (B 1) hm hV)).abs.add
      ((read_cont (B 2) hm hW).add (read_cont (B 3) hm hY)).abs).add
        (f.contMDiff.continuous.comp hm).continuousAt.abs
  obtain ⟨C,hC⟩ := hc.bddAbove
  exact ⟨C,fun t ht y hy u v hu hv => hC ⟨t,ht,y,hy,u,v,hu,hv,rfl⟩⟩

omit [SigmaCompactSpace M] [T2Space M] in
theorem radial [NeZero n] (G : SmoothRiemannianMetric Iₙ M) (z : Cx) :
    ∃ c : ℝ, ∃ u : Cx, 0 ≤ c ∧ mag G u = 1 ∧ c • u = z := by
  by_cases hz : z = 0
  · let : Nontrivial Tx := inferInstanceAs (Nontrivial (EuclideanSpace ℝ (Fin n)))
    obtain ⟨v,hv⟩ := exists_ne (0 : Tx)
    obtain ⟨c,_,hc⟩ := scale_unit G (u := (v,0)) (fun h => hv (congrArg Prod.fst h))
    exact ⟨0,_,le_rfl,hc,(zero_smul _ _).trans hz.symm⟩
  obtain ⟨c,hc,hu⟩ := scale_unit G hz
  exact ⟨c⁻¹,_,(inv_pos.mpr hc).le,hu,inv_smul_smul₀ hc.ne' _⟩

theorem control {x y z c d A : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : |x| + |y| + |z| ≤ C) (h : A ≤ c*x + d*y - (c^2 + d^2) - z) :
    c ≤ C ^ 2 + C - A + 1 ∧ d ≤ C ^ 2 + C - A + 1 := by
  have hx : x ≤ C := by linarith [le_abs_self x,abs_nonneg y,abs_nonneg z]
  have hy : y ≤ C := by linarith [le_abs_self y,abs_nonneg x,abs_nonneg z]
  have hz : -z ≤ C := by linarith [neg_le_abs z,abs_nonneg x,abs_nonneg y]
  have he : c^2 + d^2 ≤ 2*(C ^ 2 + C - A) := by
    nlinarith only [mul_le_mul_of_nonneg_left hx hc,mul_le_mul_of_nonneg_left hy hd,hz,
      h,sq_nonneg (c-C),sq_nonneg (d-C)]
  constructor <;> nlinarith [sq_nonneg (c-1),sq_nonneg (d-1)]

omit [SigmaCompactSpace M] [T2Space M] in
theorem scale_bound {c d A : ℝ} (hu : mag G u = 1) (hv : mag G v = 1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : size B f u v ≤ C)
    (ht : A ≤ test G B f (c • u) (d • v)) :
    c ≤ C ^ 2 + C - A + 1 ∧ d ≤ C ^ 2 + C - A + 1 := by
  apply control hc hd hs
  have hm (a : ℝ) (p : Cx) : mag G (a • p) = a^2 * mag G p :=
    weight_scale G x p.1 p.2 a
  rw [test,hm,hm,hu,hv] at ht
  simp only [linear,Prod.smul_fst,Prod.smul_snd,map_smul,smul_eq_mul] at ht
  linarith only [ht]

end Barrier

end Deform

end Isotropic

end Paper
end AncientKRF
end
