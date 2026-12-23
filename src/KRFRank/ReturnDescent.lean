import KRFRank.JointMinimum

/-! # Following the fastest returning descending direction to a relative minimum -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
variable {J : TangentJ (𝓡 n) M}

open TwoPlanes DifferentialGeometry.Geometry.Operator
open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n

local notation "Rk" => Module.finrank ℝ Eu

local notation "TM" => TangentBundle I₁ M
local notation "Tw" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; Eu, Tw⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Geodesic.Equation
open TensorNabla TensorNabla.Regularity

variable {A : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M} {θ σ a b t r : ℝ} {x p q : M}
    {u v : TangentSpace (𝓡 n) x} {hk : IsKahler G J} {h : StrictShrinker G J f}

variable [CompactSpace M]

open EntropyRigidity
variable [NeZero n]

variable [ConnectedSpace M] {d z e m : ℕ}

variable {H : FastSlice h p q r} {y : M}

theorem lift_turn {s u : ℝ} (ht : 0 < t) (hs : s ≠ 0)
    (h₁ : Real.cos (s*(2*Real.pi/t)) = 1)
    (h₂ : Real.cos (u*(2*Real.pi/|s|)) = 1) : Real.cos (u*(2*Real.pi/t)) = 1 := by
  have he : Real.cos (|s| *(2*Real.pi/t)) = 1 := by
    rcases abs_choice s with h|h
    · rwa [h]
    rwa [h,neg_mul,Real.cos_neg]
  obtain ⟨k,_,hk⟩ := turn_of_positive ht (abs_pos.mpr hs) he
  obtain ⟨l,hl⟩ := (Real.cos_eq_one_iff _).mp h₂
  apply (Real.cos_eq_one_iff _).mpr
  refine ⟨(k:ℤ)*l,?_⟩
  rw [hk,Int.cast_mul,Int.cast_natCast,mul_assoc,hl,mul_left_comm]

omit [ConnectedSpace M] in
theorem StrictShrinker.return_descent (h : StrictShrinker G J f)
    (hx : gradFun G f x = 0) (ht : 0 < t)
    (hv : v ≠ 0) (hw : Weight G x v a) (ha : σ*a < 0)
    (hc : Real.cos (a*(2*Real.pi/t)) = 1) :
    ∃ (s : ℝ) (y : M), |a| ≤ |s| ∧ gradFun G f y = 0 ∧
      y ∈ fixedComponent (action h.kahler f (2*Real.pi/|s|)) x ∧
      y ∈ fixedComponent (action h.kahler f (2*Real.pi/t)) x ∧
      ReturnSign G y (2*Real.pi/t) σ := by
  obtain ⟨e,c,he,he'⟩ := weight_basis h.kahler h.positive x
  obtain ⟨j,hj⟩ := hw.in_basis hv he he'
  let A := Finset.univ.filter (fun i => σ*c i < 0 ∧ Real.cos (c i*(2*Real.pi/t)) = 1)
  have hj' : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hj]; exact ⟨ha,hc⟩⟩
  obtain ⟨k,hk,hm⟩ := A.exists_max_image (fun i => |c i|) ⟨j,hj'⟩
  obtain ⟨hs,hret⟩ := (Finset.mem_filter.mp hk).2
  have hn := right_ne_zero_of_mul hs.ne
  obtain ⟨y,hy,hy',_,hu⟩ := h.index_step hx (by simp [he] : G.inner x (e k) (e k) = 1)
    (he' k) hn he he'
  refine ⟨c k,y,by rw [← hj]; exact hm j hj',hy',hy,
    h.fixed_lift hx ht hn hret hy,?_⟩
  obtain ⟨d,b,hd,hd'⟩ := weight_basis h.kahler h.positive y
  obtain ⟨_,ρ,hρ⟩ := hu d b hd hd'
  intro w u hw' hu' ht'
  obtain ⟨l,rfl⟩ := hu'.in_basis hw' hd hd'
  obtain ⟨i,rfl⟩ := ρ.surjective l
  have hi := (Newton.paired_phase (lift_turn ht hn hret (hρ i).2)).mpr ht'
  have hi' : c k * c i ≤ (c k)^2 := by
    rcases lt_or_ge (σ*c i) 0 with he|he
    · have hg := hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,hi⟩)
      calc
        _ ≤ |c k * c i| := le_abs_self _
        _ ≤ (c k)^2 := by
          rw [abs_mul,← sq_abs,sq]
          exact mul_le_mul_of_nonneg_left hg (abs_nonneg _)
    have hu : c k*c i ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ (sq_pos_of_ne_zero (left_ne_zero_of_mul hs.ne))
      convert mul_nonpos_of_nonpos_of_nonneg hs.le he using 1
      ring
    exact hu.trans (sq_nonneg _)
  have hu : c k * b (ρ i) ≤ 0 := by
    linarith only [hi',spectral_drop hn (hρ i).1 (hρ i).2]
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero hn)
  convert mul_nonneg_of_nonpos_of_nonpos hs.le hu using 1
  ring


end Soliton
end AncientKRF
end
