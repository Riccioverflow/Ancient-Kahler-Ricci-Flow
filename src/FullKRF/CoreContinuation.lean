import FullKRF.LocalCore

/-! # Continuous induction for the small terminal ball -/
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
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Metric.Family
variable {S : SolutionFamily (I := 𝓡 n) (M := M)} {i m : ℕ} {Q C ε : ℝ}
variable {D a r : ℝ} {p x y : M}


private theorem compact_continuation {X Y : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K) {f : X × Y → ℝ} (hf : Continuous f)
    (c : ℝ) (x₀ : X) (h₀ : ∀ y ∈ K, f (x₀,y) ≤ c)
    (himp : ∀ x : X, (∀ y ∈ K, f (x,y) ≤ c) → ∀ y ∈ K, f (x,y) < c) :
    ∀ x : X, ∀ y ∈ K, f (x,y) ≤ c := by
  let E := {x : X | ∀ y ∈ K, f (x,y) ≤ c}
  have hc : IsClosed E := by
    have he : E = ⋂ y ∈ K, {x : X | f (x,y) ≤ c} := by ext; simp [E]
    rw [he]
    exact isClosed_biInter fun _ _ => isClosed_le
      (hf.comp (continuous_id.prodMk continuous_const)) continuous_const
  have ho : IsOpen E := by
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨U,V,hU,_,hxU,hKV,hUV⟩ :=
      generalized_tube_lemma (isCompact_singleton (x := x)) hK
        (isOpen_lt hf (continuous_const (y := c))) (by
          rintro ⟨z,y⟩ ⟨hz,hy⟩
          obtain rfl : z = x := hz
          exact himp _ hx y hy)
    exact ⟨U,fun z hz y hy => le_of_lt (hUV (show (z,y) ∈ U ×ˢ V from ⟨hz,hKV hy⟩)),
      hU,hxU (mem_singleton _)⟩
  have hh : E = univ := IsClopen.eq_univ ⟨hc,ho⟩ ⟨x₀,h₀⟩
  exact fun x => show x ∈ E by rw [hh]; trivial

namespace UnitFlow
variable (h : UnitFlow S J p D κ)
include h

theorem retention (ha : a ∈ Icc (-D) 0)
    (hh : ∀ y ∈ riemannianClosedBallOf (S.metric 0) p (1/16), capDist S p a y ≤ 1/8) :
    Retains S p a := by
  intro t ht y hy
  have he := hh y hy
  apply cap_le (by norm_num : (0:ℝ) ≤ 1/8)
  apply (h.antitone p y ha ⟨ha.1.trans ht.1,ht.2⟩ ht.1).trans
  change riemannianEDistOf (S.metric a) p y ≤ _
  rw [cap_edist (show capDist S p a y < 1/2 by linarith)]
  exact ENNReal.ofReal_le_ofReal he

set_option maxHeartbeats 320000 in
theorem continuation
    (hstep : ∀ a ∈ Icc (-D) 0, Retains S p a →
      ∀ y ∈ riemannianClosedBallOf (S.metric 0) p (1/16), capDist S p a y < 1/8) :
    Retains S p (-D) := by
  let I := Icc (-D) 0
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let K := riemannianClosedBallOf (S.metric 0) p (1/16)
  let f := fun q : I × M => capDist S p q.1.val q.2
  have hf : Continuous f := (h.toLocalKahler.continuous h.compactOne).comp_continuous
    (f := fun q : I × M => (q.1.val,q.2))
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    (fun q => ⟨q.1.property,trivial⟩)
  have hK : IsCompact K := h.compactOne.of_isClosed_subset
    (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf (S.metric 0) p (1/16))
    (riemannianClosedBallOf_mono (S.metric 0) p (by norm_num : (1:ℝ)/16 ≤ 1))
  have hD : -D ∈ I := ⟨le_rfl,h.zero.1⟩
  have h₀ (y : M) (hy : y ∈ K) : f (⟨0,h.zero⟩,y) ≤ 1/8 :=
    (cap_le (S := S) (p := p) (t := 0) (y := y)
      (by norm_num : (0:ℝ) ≤ 1/16) hy).trans (by norm_num)
  have himp (z : I) (hz : ∀ y ∈ K, f (z,y) ≤ 1/8) : ∀ y ∈ K, f (z,y) < 1/8 :=
    hstep z.val z.property (h.retention z.property hz)
  exact h.retention hD
    (compact_continuation (X := I) (Y := M) (K := K) (f := f) hK hf
      (1/8) ⟨0,h.zero⟩ h₀ himp ⟨-D,hD⟩)

end UnitFlow

end Paper
end AncientKRF
end
