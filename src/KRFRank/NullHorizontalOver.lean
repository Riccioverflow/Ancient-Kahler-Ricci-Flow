import KRFRank.PairBoundsOver

/-! # Contact with a compactly supported bilinear test on a possibly noncompact flow -/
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

set_option maxHeartbeats 1800000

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
local notation "j" => J x
local notation "W" => weight g x u v
local notation "A" => vec4 (I := I) u (J x u) v (J x v)
variable {f : C^∞⟮I,M;ℝ⟯} {K b ε t C r N : ℝ}

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] {F : AncientFlow I M}

theorem peak_outside {N C r t h a b : ℝ} (hN : 1 ≤ N) (hh : 0 ≤ h) (ha : a ≤ b) :
    peak N C r t h a ≤ peak N C r r 0 b := by
  have hp : 0 < N := zero_lt_one.trans_le hN
  unfold peak
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,neg_zero,zero_add]
  apply le_trans (add_le_of_nonpos_left (neg_nonpos.mpr hh))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold boost
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub ha (le_add_of_nonneg_right (by positivity))) (sq_nonneg N)

theorem null_horizontal_over {K' : Set M} (hK : IsCompact K') (hx : x ∈ K') (hk : F.Kahler J) (hb : F.HasBK J) (hr : r < 0)
    (hu : weight (F.S.metric r) x u v = 1)
    (hz : bisec (paperRm (F.S.metric r) x) (J x) u v = 0) (B : B₂) (f : Fn)
    (ho : ∀ y ∉ K', ∀ z w, formAt B y z w - f y ≤ formAt B x u v - f x) :
    ∃ y : M, ∃ z w, weight (F.S.metric r) y z w = 1 ∧
      bisec (paperRm (F.S.metric r) y) (J y) z w = 0 ∧
      formAt B x u v - f x ≤ formAt B y z w - f y ∧
      ∀ a, metricNabla0S (F.S.metric r) B y (vec3 a z w) =
        mvfderiv (I := I) (f : M → ℝ) y a := by
  let ρ := -r/2
  have hρ : 0 < ρ := by unfold ρ; linarith only [hr]
  have h₀ : r+ρ < 0 := by unfold ρ; linarith only [hr]
  have hi : r ∈ Icc (r-ρ) (r+ρ) := ⟨sub_le_self _ hρ.le,le_add_of_nonneg_right hρ.le⟩
  obtain ⟨C,hC,hP⟩ := pair_form_bound_over hK F B (r-ρ) h₀
  let O := PairData (SmoothField I M)
  let V := observations F J B f C r
  let P := pairRangeOver F K' (r-ρ) (r+ρ) V
  let τ (p : O) := p.1
  let H₀ (p : O) := p.2.1
  let Z (p : O) := p.2.2.1
  let D (X : SmoothField I M) (p : O) := p.2.2.2.1 X
  let L (X : SmoothField I M) (p : O) := p.2.2.2.2 X
  have hD (X) : Continuous (D X) :=
    (continuous_apply X).comp (continuous_fst.comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hL (X) : Continuous (L X) :=
    (continuous_apply X).comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hA : Continuous Z := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hH : Continuous H₀ := continuous_fst.comp continuous_snd
  have hn (p) (hp : p ∈ P) : 0 ≤ H₀ p := by
    obtain ⟨s,hs,y,_,z,w,_,rfl⟩ := hp
    have ht := hs.2.trans h₀.le
    exact (complexBK_iff ((hk s ht).identities y)).mp (hb s ht y) z w
  have hp : V r x u v ∈ P := ⟨r,hi,x,hx,u,v,hu,rfl⟩
  have hs : IsCompact P := observations_over hK hk B f C r (r-ρ) h₀
  have hh := parabolic_contact hs (T := τ) continuous_fst hH hA D L hD hL hρ hn
    hp (r := r) rfl hz
  have ht : ∃ p ∈ P, Z (V r x u v) ≤ Z p ∧ τ p = r ∧ H₀ p = 0 ∧ ∀ X, D X p = 0 := by
    apply hh
    intro b N hN p hpt htr hm hd X
    obtain ⟨s,hst,y,hy,z,w,hw,rfl⟩ := hpt
    refine peak_derivative (B := B) (f := f) (b := b) (t := s) (x := y) (u := z) (v := w)
      (N := N) (C := C) (r := r) (ρ := ρ)
      hk hb h₀ htr hN hw hC (hP s hst y hy) hd ?_ (X y)
    intro t hti q a d had
    by_cases hq : q ∈ K'
    · have hinside := hm (show V t q a d ∈ P from ⟨t,hti,q,hq,a,d,had,rfl⟩)
      dsimp only [τ,H₀,Z,V,observations] at hinside
      exact hinside
    have hn' := (complexBK_iff ((hk t (hti.2.trans h₀.le)).identities q)).mp
      (hb t (hti.2.trans h₀.le) q) a d
    have hn'' := peak_outside (C := b) (r := r) (t := t) hN hn' (ho q hq a d)
    have htest := hm hp
    dsimp only [τ,H₀,Z,V,observations] at htest
    rw [hz] at htest
    exact hn''.trans htest
  obtain ⟨p,⟨s,_,y,_,z,w,hw,rfl⟩,hval,hτ,hb',hD'⟩ := ht
  change s = r at hτ
  subst s
  refine ⟨y,z,w,hw,hb',hval,fun a => ?_⟩
  obtain ⟨X,hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) y a
  rw [← hX]
  exact sub_eq_zero.mp (hD' X)


end AncientKRF.TwoPlanes
end
