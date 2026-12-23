import FullKRF.PicBarrierLevels
import FullKRF.PicBarrierPeak
import KRFRank.NullHorizontalOver

/-! # Horizontal stationarity at maxima on the complex null set of a negative slice -/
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
set_option maxHeartbeats 2400000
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

open Harnack
variable [NeZero n] {S : Set M} {ρ : ℝ}

theorem horizontal_contact (h : WeakPIC2 F) (hS : IsCompact S) (hx : x ∈ S)
    (hρ : 0 < ρ) (hr : r+ρ < 0) (hz : sec (F.S.metric r) u v = 0)
    (B : Quad) (f : Fn)
    (ho : ∀ s ∈ Icc (r-ρ) (r+ρ), ∀ y ∉ S, ∀ p q : TangentSpace Iₙ y × TangentSpace Iₙ y,
      test (F.S.metric s) B f p q ≤ test (F.S.metric r) B f u v) :
    ∃ y ∈ S, ∃ z w : TangentSpace Iₙ y × TangentSpace Iₙ y, sec (F.S.metric r) z w = 0 ∧
      test (F.S.metric r) B f u v ≤ test (F.S.metric r) B f z w ∧
      ∀ a, horizontal (F.S.metric r) B f z w a = 0 := by
  let O := PairData (SmoothField Iₙ M)
  let Z := test (F.S.metric r) B f u v
  let P := levels F S B f r (r-ρ) (r+ρ) Z
  let τ (p : O) := p.1
  let H (p : O) := p.2.1
  let A (p : O) := p.2.2.1
  let D (X : SmoothField Iₙ M) (p : O) := p.2.2.2.1 X
  let L (X : SmoothField Iₙ M) (p : O) := p.2.2.2.2 X
  have hi : r ∈ Icc (r-ρ) (r+ρ) := ⟨sub_le_self _ hρ.le,le_add_of_nonneg_right hρ.le⟩
  have hp : observe F B f r r x u v ∈ P := ⟨r,hi,x,hx,u,v,le_rfl,rfl⟩
  have hn : ∀ y ∈ P, 0 ≤ H y := by
    rintro _ ⟨t,ht,y,_,a,b,_,rfl⟩
    exact sec_nonneg (h t (ht.2.trans hr.le) y) a b
  have hD (X) : Continuous (D X) :=
    (continuous_apply X).comp continuous_snd.snd.snd.fst
  have hL (X) : Continuous (L X) :=
    (continuous_apply X).comp continuous_snd.snd.snd.snd
  have hc := levels_compact F hS B f r (r-ρ) Z hr
  have hh := parabolic_contact hc (T := τ) (A := A) continuous_fst continuous_snd.fst
    continuous_snd.snd.fst D L hD hL hρ hn hp (r := r) rfl hz
  have ht : ∃ p ∈ P, Z ≤ A p ∧ τ p = r ∧ H p = 0 ∧ ∀ X, D X p = 0 := by
    apply hh
    intro C N hN p hP ht hm hd X
    obtain ⟨s,hs,y,hy,z,w,_,rfl⟩ := hP
    have hu : s ∈ Ioo (r-ρ) (r+ρ) := by
      change |s-r| < ρ at ht
      rw [abs_lt] at ht
      constructor <;> linarith only [ht.1,ht.2]
    dsimp only [D,L,τ,H,A,observe] at hd ⊢
    refine peak_derivative (F := F) (B := B) (f := f) (C := C) (r := r)
      (x := y) (u := z) (v := w) (hu.2.trans hr) hN ?_ hd (X y)
    filter_upwards [isOpen_Ioo.mem_nhds hu] with t hti
    have hti' := Ioo_subset_Icc_self hti
    intro m a b
    by_cases ha : test (F.S.metric t) B f a b ≤ Z
    · have h₀ := peak_outside (C := C) (r := r) (t := t) hN
        (sec_nonneg (h t (hti'.2.trans hr.le) m) a b) ha
      have hv := hm hp
      dsimp only [τ,H,A,observe] at hv
      rw [hz] at hv
      exact h₀.trans hv
    have hm' : m ∈ S := by
      by_contra ht'
      exact ha (ho t hti' m ht' a b)
    have hh' := hm (show observe F B f r t m a b ∈ P from ⟨t,hti',m,hm',a,b,(not_le.mp ha).le,rfl⟩)
    dsimp only [τ,H,A,observe] at hh'
    exact hh'
  obtain ⟨_,⟨s,hs,y,hy,z,w,_,rfl⟩,hval,hτ,hz',hD'⟩ := ht
  change s = r at hτ
  subst s
  dsimp only [H,A,D,observe] at hz' hval hD'
  refine ⟨y,hy,z,w,hz',hval,fun a => ?_⟩
  obtain ⟨X,hX⟩ := ContMDiffSection.exists_eq_at (I := Iₙ) (F := EuclideanSpace ℝ (Fin n))
    (V := (TangentSpace Iₙ : M → Type _)) (n := (⊤ : ℕ∞)) y a
  rw [← hX]
  exact hD' X

theorem compact_contact [CompactSpace M] (h : WeakPIC2 F) (hr : r < 0)
    (hz : sec (F.S.metric r) u v = 0) (B : Quad) (f : Fn) :
    ∃ y : M, ∃ z w : TangentSpace Iₙ y × TangentSpace Iₙ y, sec (F.S.metric r) z w = 0 ∧
      test (F.S.metric r) B f u v ≤ test (F.S.metric r) B f z w ∧
      ∀ a, horizontal (F.S.metric r) B f z w a = 0 := by
  obtain ⟨y,_,hy⟩ := horizontal_contact h isCompact_univ (mem_univ x)
    (show 0 < -r/2 by linarith) (by linarith) hz B f (by simp)
  exact ⟨y,hy⟩

end Barrier

end Deform

end Isotropic

end Paper
end AncientKRF
end
