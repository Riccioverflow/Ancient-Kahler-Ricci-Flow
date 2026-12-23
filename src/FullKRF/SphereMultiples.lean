import FullKRF.SphereOrbits

/-! # Periods and division of returns near the base point -/
noncomputable section
open Bundle Manifold Set Filter
open scoped ContDiff Manifold ENNReal Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace AncientKRF
namespace Paper
namespace RoundSphere
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 n) x)]
  [IsRiemannianManifold (𝓡 n) X]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : X => TangentSpace (𝓡 n) x)]
  [CompactSpace X] [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
  (g : SmoothRiemannianMetric (𝓡 n) X) (hE : IsMetricNorm g)

include hE
local notation "geo" => intrinsicGeodesic g hE
local notation "En" => EuclideanSpace ℝ (Fin n)

open DifferentialGeometry.Geometry.Metric.Coordinates

theorem multiples (hg : GlobalSymmetry g) (p : X)
    (v w : TangentSpace (𝓡 n) p) (t u : ℝ)
    (h : geo p v t = geo p w u) (k : ℕ) :
    geo p v (k*t) = geo p w (k*u) := by
  induction k using Nat.twoStepInduction with
  | zero => simp only [Nat.cast_zero,zero_mul,intrinsicGeodesic_zero]
  | one => simpa using h
  | more k h₀ h₁ =>
    obtain ⟨s,hx,_,hd,hs⟩ := hg (geo p w ((k.succ:ℕ)*u))
    have he := congrArg s h₀
    rw [reflect_at g hE hx hd hs _ _ _ _ h₁,reflect_at g hE hx hd hs p w
      ((k.succ:ℕ)*u) _ rfl] at he
    push_cast at he ⊢
    convert he using 2 <;> ring

variable {p q : X} {s : X ≃ₘ⟮𝓡 n,𝓡 n⟯ X} {R B : ℝ} (h : Pole g hE p q s R B)
include h

theorem divide_return (v : TangentSpace (𝓡 n) p) (t : ℝ) (k : ℕ) (hk : 0 < (k:ℝ))
    (hs : (k:ℝ)*dist p (geo p v t) ≤ R) (hr : geo p v (k*t) = p) :
    geo p v t = p := by
  obtain ⟨w,hw,he⟩ := Conjugacy.Motion.minimizing_vector g hE p (geo p v t)
  change geo p w 1 = geo p v t at hw
  have hm := (multiples g hE h.symm p w v 1 t hw k).trans hr
  rw [mul_one] at hm
  have hd := h.short ((k:ℝ) • w) (by rw [sqrt_inner_smul,abs_of_pos hk,he]; exact hs)
  rw [intrinsicGeodesic_smul,hm,dist_self,sqrt_inner_smul,abs_of_pos hk,he] at hd
  exact (dist_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left hk.ne')).symm

theorem double_iff (v : TangentSpace (𝓡 n) p) (a : ℝ) :
    geo p v (2*a) = p ↔ s (geo p v a) = geo p v a := by
  rw [h.rev,← dist_eq_zero,← dist_eq_zero (x := geo p v (-a)),dist_comm (geo p v (-a)),
    dist_shift g hE h.symm,sub_neg_eq_add,two_mul]

theorem even_period {v : TangentSpace (𝓡 n) p} (hv : geo p v 1 = q)
    (hl : Real.sqrt (g.inner p v v) = dist p q)
    {a : ℝ} (ha : 0 < a) (he : geo p v a = p) :
    ∃ k : ℕ, 0 < (k:ℝ) ∧ a = k*2 := by
  have hp := (double_iff g hE h v 1).mpr (by rw [hv,h.fix])
  rw [mul_one] at hp
  let k := ⌊a/2⌋₊
  have hk : (k:ℝ) ≤ a/2 := Nat.floor_le (by positivity)
  have hk' : a/2 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hh : geo p v (k*2) = p := by
    have hm := multiples g hE h.symm p v v 2 0 (hp.trans (intrinsicGeodesic_zero g hE p v).symm) k
    rwa [mul_zero,intrinsicGeodesic_zero] at hm
  let t := a - k*2
  have ht : geo p v t = p := by
    apply dist_eq_zero.mp
    dsimp only [t]
    rw [← dist_shift g hE h.symm,he,hh,dist_self]
  have hq := dist_pos.mpr h.other.symm
  have h0 : t = 0 := by
    have h1 : 0 ≤ t := by dsimp [t]; linarith
    have h2 : t < 2 := by dsimp [t]; linarith
    by_contra hne
    have ht' := lt_of_le_of_ne h1 (Ne.symm hne)
    rcases le_total t 1 with ht1|ht1
    · have hc := Geodesic.dist_intrinsicGeodesic_le_mul g hE p v ht1
      rw [ht,hv,hl] at hc
      nlinarith
    have hc := Geodesic.dist_intrinsicGeodesic_le_mul g hE p v ht1
    rw [ht,hv,hl,dist_comm] at hc
    nlinarith
  have heq := sub_eq_zero.mp h0
  exact ⟨k,by linarith,heq⟩

end RoundSphere

end Paper
end AncientKRF
end
