import KRFRank.InitialFrame
import KRFRank.AngleStep

/-! # Two frames along the same outgoing geodesic -/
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

theorem PhaseFrame.advance (hs : gradientRicciSoliton G f 1) (hb : StrictBK G J)
    (hγ : ContMDiff Iᵣ I₁ ∞ γ) (hg : IsGeodesic G γ)
    (hfix : ∀ s, action hk f t (γ s) = γ s) (hi : improving G f σ (γ 0) D)
    {w : ι → Tw (γ 0)} (H : PhaseFrame G J (action hk f t) p α σ B δ (γ 0) w) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), σ * f (γ 0) < σ * f (γ s) ∧
      ∃ (d : ι → Tw (γ s)) (ε : ℝ), δ < ε ∧
        PhaseFrame G J (action hk f t) p α σ B ε (γ s) d := by
  choose L hL hL' using fun i => line_transport hk hγ (w i)
  have he : PhaseFrame G J (action hk f t) p α σ B δ (γ 0) (fun i => L i 0) :=
    (show (fun i => L i 0) = w from funext hL).symm ▸ H
  have hh (i) := (hL' i).mono fun _ ht => And.intro ht.1 ht.2.1
  filter_upwards [PhaseFrame.along (L := L) hk hs hb hγ hg hfix hi he hh] with s h
  exact ⟨h.1,fun i => L i s,h.2⟩

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem PhaseFrame.launch (H : PhaseFrame G J (action hk f t) x α σ B 0 x e)
    (hs : gradientRicciSoliton G f 1) (hb : StrictBK G J)
    (hx : gradFun G f x = 0) (hw : Weight G x v a) (hv : G.inner x v v = 1)
    (ha : 0 < σ*a) (hr : v ∈ returnSpace (action hk f t) x)
    {u : κ → Tw x} (he : ∀ i j, G.inner x (u i) (u j) = if i = j then 1 else 0)
    (hu : ∀ i, u i ∈ returnSpace (action hk f t) x)
    (ho : ∀ i, G.inner x v (u i) = 0)
    (h₀ : ∀ c, σ * hessFun G f x (combination u c) (combination u c) ≤ 0) :
    ∃ (z : M) (d : ι → Tw z) (w : Fin (Fintype.card κ + 1) → Tw z)
      (δ ε : ℝ), 0 < δ ∧ 0 < ε ∧ σ * f x < σ * f z ∧
      PhaseFrame G J (action hk f t) x α σ B δ z d ∧
      ReducedFrame G f (action hk f t) x (f x) ε z w := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hc : RiemannianMetricComplete G := by constructor; infer_instance
  obtain ⟨γ,hγ,hg,hstart,hd,hfix⟩ := fixed_geodesic hc (action hk f t)
    (action_isometry hk hs t) (fixed_apply H.mem) v (mem_returnSpace.mp hr)
  subst x
  have hv' : velocity (I := I₁) γ 0 = v := hd
  subst v
  have hi : improving G f σ (γ 0) (mfderiv Iᵣ I₁ γ 0 (1:ℝ)) := .inr ⟨hx,a,hw,hv,ha⟩
  have h₁ := H.advance hs hb hγ hg hfix hi
  have h₂ := initial_frame hk hs hb hγ hg hfix hx hw hv ha hr he hu ho h₀
  obtain ⟨s,⟨hf,d,δ,hδ,hD⟩,hW⟩ := (h₁.and h₂).exists
  obtain ⟨w,ε,hε,hW⟩ := hW hf
  exact ⟨γ s,d,w,δ,ε,hδ,hε,hf,hD,hW⟩


end Soliton
end AncientKRF
end
