import KRFRank.ResidueSum
import KRFRank.SolitonCubic

/-! # Algebraic constraints on the potentials at isolated critical points -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton
open EntropyRigidity TwoPlanes

local notation "Eu" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓡 4

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric (𝓡 4) M} {J : TangentJ (𝓡 4) M}
  {f : C^∞⟮𝓡 4,M;ℝ⟯} {p : M} {a b : ℝ}
  {e : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)}

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {D : PartialDiffeomorph (𝓡 4) (𝓡 4) (EuclideanSpace ℝ (Fin 4)) M ∞}

open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Analysis.Integration.Measure
open DifferentialGeometry.Analysis.Integration.Measure.Parametric
open MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I₄ M
variable {φ : ℝ → ℝ}

variable [CompactSpace M]

variable {S : Finset M}

/-- A complete list of the critical points, all nondegenerate. -/
def IsCriticalList (g : SmoothRiemannianMetric I₄ M) (f : M → ℝ) (S : Finset M) : Prop :=
  (∀ x ∈ S, gradFun g f x = 0 ∧ hessianProduct g x ≠ 0) ∧
  ∀ x, gradFun g f x = 0 → x ∈ S

theorem critical_list [ConnectedSpace M] (hc : RiemannianMetricComplete g)
    (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1) (hb : ∀ x, BKAt g J x)
    (hr : ∀ x, gradFun g f x = 0 → hessianProduct g x ≠ 0) :
    ∃ S, IsCriticalList g f S := by
  classical
  have h := finite_nondegenerate hc hk hs hb
  exact ⟨h.toFinset,fun _ hx => h.mem_toFinset.mp hx,
    fun x hx => h.mem_toFinset.mpr ⟨hx,hr x hx⟩⟩

def criticalSum (g : SmoothRiemannianMetric I₄ M) (f : M → ℝ) (S : Finset M) (k : ℕ) :=
  ∑ x ∈ S, (f x - 2)^k / hessianProduct g x

theorem IsCriticalList.constant_test (h : IsCriticalList g f S)
    (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x) :
    criticalSum g f S 0 = 0 := by
  have he := residue_sum hs hn hk hb (φ := fun _ => 1) contDiff_const S h.1
    (fun x hx _ => h.2 x hx)
  refine (mul_eq_zero.mp (show (residueMass * 8) * criticalSum g f S 0 = 0 from ?_)).resolve_left
    (mul_ne_zero residueMass_pos.ne' (by norm_num))
  simp at he
  rw [he,criticalSum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [residue]; ring

theorem IsCriticalList.linear_test (h : IsCriticalList g f S)
    (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x) :
    criticalSum g f S 1 = 0 := by
  have he := residue_sum hs hn hk hb (φ := fun x => x - 2) (by fun_prop) S h.1
    (fun x hx _ => h.2 x hx)
  have hd : deriv (fun x : ℝ => x - 2) = fun _ => 1 :=
    funext fun x => ((hasDerivAt_id' x).sub_const 2).deriv
  have hz : (residueMass * 8) * criticalSum g f S 1 = 0 := by
    rw [hd] at he
    simp only [deriv_const',integral_zero] at he
    rw [he,criticalSum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [residue]; ring
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero residueMass_pos.ne' (by norm_num))

theorem IsCriticalList.cubic_test (h : IsCriticalList g f S)
    (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x) :
    (∫ x, f x - 2 ∂μg g) = (residueMass * 8 / 6) * criticalSum g f S 3 := by
  have he := residue_sum hs hn hk hb cubic_smooth S h.1 (fun x hx _ => h.2 x hx)
  rw [cubic_deriv_two] at he
  rw [he,criticalSum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [residue,cubic]; ring

end AncientKRF.Soliton
end
