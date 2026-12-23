import KRFRank.PairTouchTrace
import KRFRank.PairTouchTime

/-! # Horizontal derivative estimate at an interior parabolic maximum -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

local notation "TM" => TangentBundle I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
local notation "Fn" => C^∞⟮I,M;ℝ⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {S : Set (TangentBundle I M)} {m : ℝ}


local notation "Vx" => TangentSpace I x
local notation "T" => paperRm g x
local notation "j" => J x
local notation "W" => weight g x u v
local notation "A" => vec4 (I := I) u (J x u) v (J x v)
variable {f : C^∞⟮I,M;ℝ⟯} {K b ε t C r N : ℝ}

open DifferentialGeometry.Analysis.Calculus

def pairDiff (g : SmoothRiemannianMetric I M) (B : B₂) (f : Fn) (x : M)
    (u v w : TangentSpace I x) : ℝ :=
  metricNabla0S g B x (vec3 w u v) - mvfderiv (I := I) (f : M → ℝ) x w

def pairCost (g : SmoothRiemannianMetric I M) (B : B₂) (f : Fn) (C : ℝ) (x : M)
    (u v : TangentSpace I x) : ℝ :=
  18*C*rate g x u v + (Rk:ℝ)*(18*C)^2 + formRate g B x u v -
    (roughLap0SField g B x (vec2 u v) - laplacian (leviCivitaConnection g) g f x)

private theorem cancel_pair {p d R Q H L G n : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hn : 0 ≤ n)
    (hh : d*(L + K*p^2) ≤ -H) (hr : -(18*C*d*R+n*(18*C*d)^2) ≤ 2*Q)
    (he : H-2*Q+d*(G-2*N*(t-r)) = 0) :
    K*p^2 ≤ 18*C*R + n*(18*C)^2 + G - L - 2*N*(t-r) := by
  apply le_of_mul_le_mul_left _ hd
  have h₁ := mul_le_mul_of_nonneg_left hd' (show 0 ≤ d*n*(18*C)^2 by positivity)
  linarith only [h₁,hh,hr,he]

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] in
theorem pairDiff_scale (g : SmoothRiemannianMetric I M) (B : B₂) (f : Fn) (x : M)
    (u v w : TangentSpace I x) (s : ℝ) :
    pairDiff g B f x u v (s • w) = s * pairDiff g B f x u v w := by
  have h₁ : Function.update (vec3 (I := I) w u v) 0 (s • w) = vec3 (I := I) (s • w) u v := by
    funext i; fin_cases i <;> rfl
  have h₂ : Function.update (vec3 (I := I) w u v) 0 w = vec3 (I := I) w u v := by
    funext i; fin_cases i <;> rfl
  have hs := (metricNabla0S g B x).map_update_smul (vec3 w u v) 0 s w
  rw [h₁,h₂,smul_eq_mul] at hs
  rw [pairDiff,pairDiff,hs,map_smul,smul_eq_mul,mul_sub]

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] {F : AncientFlow I M}

theorem PairTouch.estimate (ht : t < 0) (hk : IsKahler (F.S.metric t) J)
    (hb : NonnegBK (paperRm (F.S.metric t) x) (J x))
    (h : PairTouch (F.S.metric t) J B f u v ε K (b+N*(t-r)^2))
    (hm : IsLocalMax (fun s => pairObjective (F.S.metric s) J B f ε K (b+N*(s-r)^2) x u v) t)
    (hd : ε*slope K (b+N*(t-r)^2+f x) (formAt B x u v) ≤ 1)
    (h₀ : 0 ≤ C) (hC : ∀ z y, |formAt B x z y| ≤ C*weight (F.S.metric t) x z y)
    (w : TangentSpace I x) :
    let g := F.S.metric t
    K * (pairDiff g B f x u v w)^2 ≤
      (pairCost g B f C x u v - 2*N*(t-r))*g.inner x w w := by
  let g := F.S.metric t
  have hp : 0 < ε*slope K (b+N*(t-r)^2+f x) (formAt B x u v) :=
    mul_pos h.pos (mul_pos h.strict (Real.exp_pos _))
  have hv := (h.lower hb).vertical_bound hk hb h.unit hp.le h₀ hC
  have he := h.evolution ht hk hm
  dsimp only
  by_cases hw : w = 0
  · have hz := pairDiff_scale g B f x u v w 0
    rw [zero_smul,hw,zero_mul] at hz
    rw [hw,hz]; simp
  obtain ⟨a,ha,hw'⟩ := unit_scale hw g
  have h₁ : K * (pairDiff g B f x u v (a • w))^2 ≤ pairCost g B f C x u v - 2*N*(t-r) :=
    cancel_pair hp hd (by positivity) (h.trace hk (F.complete t ht.le) hw') (hv.reaction hk) he
  rw [pairDiff_scale] at h₁
  apply le_of_mul_le_mul_left _ (pow_pos ha 2)
  rw [mul_left_comm (a^2) (pairCost _ _ _ _ _ _ _ - _),show a^2 * g.inner x w w = 1 by
    simpa [pow_two,mul_assoc] using hw',mul_one]
  dsimp only [g] at h₁
  linarith only [h₁]


end AncientKRF.TwoPlanes
end
