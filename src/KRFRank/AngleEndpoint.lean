import KRFRank.AngleStep

/-! # A common endpoint with strict increase for all coefficient directions -/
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


variable {ι : Type} [Fintype ι] [DecidableEq ι] {δ : ℝ}
  {e : ι → TangentSpace (𝓡 n) x}


variable {α : ι → ℝ} {B : ι → ι → ℝ}

open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.TensorField.Coordinates
variable {γ : ℝ → M} {U W : ∀ s, TangentSpace (𝓡 n) (γ s)}
    {L : ι → ∀ s, TangentSpace (𝓡 n) (γ s)}
local notation "D" => mfderiv Iᵣ I₁ γ 0 (1:ℝ)

variable [CompactSpace M] [NeZero n] [Nonempty ι]

theorem PhaseFrame.move (H : PhaseFrame G J (action hk f t) p α σ B δ x e)
    (hs : gradientRicciSoliton G f 1) (hb : StrictBK G J)
    (hi : improving G f σ x v) (hv : v ∈ returnSpace (action hk f t) x) :
    ∃ (y : M) (d : ι → Tw y) (ε : ℝ), δ < ε ∧ σ * f x < σ * f y ∧
      PhaseFrame G J (action hk f t) p α σ B ε y d := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hc : RiemannianMetricComplete G := by constructor; infer_instance
  obtain ⟨γ,hγ,hg,h₀,hd,hfix⟩ := fixed_geodesic hc (action hk f t)
    (action_isometry hk hs t) (fixed_apply H.mem) v (mem_returnSpace.mp hv)
  subst x
  have hv' : mfderiv Iᵣ I₁ γ 0 (1:ℝ) = v := hd
  rw [← hv'] at hi
  choose L hL hL' using fun i => line_transport hk hγ (e i)
  have he : PhaseFrame G J (action hk f t) p α σ B δ (γ 0) (fun i => L i 0) :=
    (show (fun i => L i 0) = e from funext hL).symm ▸ H
  have hh (i) := (hL' i).mono fun _ ht => And.intro ht.1 ht.2.1
  obtain ⟨s,hf,ε,hε,hS⟩ := (PhaseFrame.along (L := L) hk hs hb hγ hg hfix hi he hh).exists
  exact ⟨γ s,fun i => L i s,ε,hε,hf,hS⟩

theorem PhaseFrame.endpoint (H : PhaseFrame G J (action hk f t) p α σ B 0 x e)
    (hs : gradientRicciSoliton G f 1) (hb : StrictBK G J)
    (hi : improving G f σ x v) (hv : v ∈ returnSpace (action hk f t) x)
    (hp : action hk f t p = p) (hσ : σ ≠ 0) :
    ∃ (y : M) (d : ι → Tw y) (ε : ℝ), 0 < ε ∧ σ * f x < σ * f y ∧
      PhaseFrame G J (action hk f t) p α σ B ε y d ∧ gradFun G f y = 0 ∧
      ∀ w ∈ returnSpace (action hk f t) y, ¬improving G f σ y w := by
  obtain ⟨z,u,ε,hε,hz,hu⟩ := H.move hs hb hi hv
  let S := {w : FramePoint n M ι | PhaseFrame G J (action hk f t) p α σ B ε w.base w.vec}
  have hc : IsCompact S := compact_phase hk hp α σ B ε
  have hw : (⟨z,u⟩ : FramePoint n M ι) ∈ S := hu
  have hf : Continuous (fun w : FramePoint n M ι => σ * f w.base) :=
    continuous_const.mul (f.contMDiff.continuous.comp FramePoint.base_cont)
  obtain ⟨w,hw',hm⟩ := hc.exists_isMaxOn ⟨_,hw⟩ hf.continuousOn
  have hd : PhaseFrame G J (action hk f t) p α σ B ε w.base w.vec := hw'
  have hn (v : Tw w.base) (h₁ : v ∈ returnSpace (action hk f t) w.base)
      (h₂ : improving G f σ w.base v) : False := by
    obtain ⟨y,d,a,ha,hy,hD⟩ := hd.move hs hb h₂ h₁
    have hd' : (⟨y,d⟩ : FramePoint n M ι) ∈ S :=
      ⟨hD.mem,hD.angle,hD.orth,fun c h => (add_le_add_left ha.le _).trans (hD.bound c h)⟩
    exact hy.not_ge (hm hd')
  refine ⟨w.base,w.vec,ε,hε,hz.trans_le (hm hw),hd,?_,hn⟩
  by_contra h
  exact hn _ (Submodule.smul_mem _ σ (grad_return hs (fixed_apply hd.mem))) (.inl ⟨h,hσ,rfl⟩)

end Soliton
end AncientKRF
end
