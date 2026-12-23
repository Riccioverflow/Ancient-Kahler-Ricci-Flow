import FullKRF.FactorIsometry

/-! # Uniform small distortion on the compact factors and transfer by isometries -/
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
universe u v u₁ v₁
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false


namespace RealFactor
variable {k m j l : ℕ} (A : RealFactor.{u} k) (B : RealFactor.{v} j)

/-- Approximation of the compact factors by two maps with controlled
cross distances. This condition is invariant under isometries of the factors. -/
def Approx (δ : ℝ) : Prop :=
  ∃ (f : A.X → B.X) (g : B.X → A.X), ∀ x y,
    B.d (f x) y ≤ (1+δ)*(A.d x (g y)+δ) ∧
    A.d x (g y) ≤ (1+δ)*(B.d (f x) y+δ)

theorem isometric_of_approx (h : ∀ δ : ℝ, 0 < δ → A.Approx B δ) : A.Isometric B := by
  let := inducedMetricSpace A.g
  let := inducedMetricSpace B.g
  suffices ∃ e : A.X ≃ B.X, ∀ x y, dist (e x) (e y) = dist x y by
    obtain ⟨e,he⟩ := this
    refine ⟨e,fun x y => ?_⟩
    change edist (e x) (e y) = edist x y
    rw [edist_dist,edist_dist,he]
  exact compact_isometry_of_pairs h

variable {A B} {D : RealFactor.{u₁} m} {E : RealFactor.{v₁} l} {δ : ℝ}

theorem Isometric.refl (A : RealFactor.{u} k) : A.Isometric A :=
  ⟨Equiv.refl _,fun _ _ => rfl⟩

theorem Isometric.symm (h : A.Isometric B) : B.Isometric A := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f.symm,fun x y => ?_⟩
  rw [← hf,f.apply_symm_apply,f.apply_symm_apply]

theorem Isometric.trans (h : A.Isometric B) (h' : B.Isometric D) : A.Isometric D := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := h'
  exact ⟨f.trans g,fun x y => (hg _ _).trans (hf x y)⟩

theorem Approx.transfer (h : A.Approx B δ) (hd : A.Isometric D) (he : B.Isometric E) :
    D.Approx E δ := by
  obtain ⟨f,g,hfg⟩ := h
  obtain ⟨u,hu⟩ := hd
  obtain ⟨v,hv⟩ := he
  refine ⟨v ∘ f ∘ u.symm,u ∘ g ∘ v.symm,fun x y => ?_⟩
  obtain ⟨x,rfl⟩ := u.surjective x
  obtain ⟨y,rfl⟩ := v.surjective y
  simp only [Function.comp_apply,Equiv.symm_apply_apply,d,hu,hv]
  exact hfg x y

theorem Approx.mono (h : A.Approx B δ) {δ' : ℝ} (hp : 0 < δ) (hle : δ ≤ δ') :
    A.Approx B δ' := by
  obtain ⟨f,g,hfg⟩ := h
  refine ⟨f,g,fun x y => ?_⟩
  obtain ⟨h₁,h₂⟩ := hfg x y
  have hy := A.d_nonneg x (g y)
  have hx := B.d_nonneg (f x) y
  have hd := hp.trans_le hle
  exact ⟨h₁.trans (by gcongr),h₂.trans (by gcongr)⟩

/-- Both the radius and the admissible distortion can be selected
before either model, using only a common diameter bound. -/
theorem uniform_approx {W δ : ℝ} (hw : 0 ≤ W) (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∃ η : ℝ, 0 < η ∧
    ∀ {k j m l : ℕ} (A : RealFactor.{u} k) (B : RealFactor.{v} j)
      (a : A.total m) (b : B.total l) (L : ℝ),
      (∀ x y, A.d x y ≤ W) → (∀ x y, B.d x y ≤ W) →
      0 ≤ L → L ≤ 1+η → StripPair A B a b R L → A.Approx B δ := by
  let t := 4*W^2 / δ^2 + 1
  have ht : 0 < t := by unfold t; positivity
  have hs : 4*W^2 ≤ (t+1)*δ^2 := by
    unfold t
    rw [add_mul,add_mul,div_mul_cancel₀ _ (by positivity : δ^2 ≠ 0)]
    nlinarith
  let R := 4*t*W + δ + 1
  have hr : 4*t*W < R := by unfold R; linarith
  have hd : δ < R := by unfold R; linarith [show 0 ≤ 4*t*W by positivity]
  have htend : Tendsto (fun e : ℝ => (1+e)^4*t) (𝓝[>] 0) (𝓝 t) := by
    have hc : Continuous (fun e : ℝ => (1+e)^4*t) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hev := htend.eventually (gt_mem_nhds (by linarith : t < t+1))
  obtain ⟨η,hη,hη'⟩ := (hev.and (eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).exists
  have hηp : 0 < η := hη'
  refine ⟨R,hδ.trans hd,min η (min δ 1),by positivity,?_⟩
  intro k j m l A B a b L ha hb hl h₀ U
  have hL : L ≤ 1+δ := h₀.trans (by gcongr; exact (min_le_right _ _).trans (min_le_left _ _))
  have hl' : L ≤ 2 := by
    linarith [(min_le_right η (min δ 1)).trans (min_le_right _ _)]
  have hu : L^4*t ≤ t+1 := by
    apply le_trans _ (le_of_lt hη)
    have : L ≤ 1+η := h₀.trans (by gcongr; exact min_le_left _ _)
    gcongr
  have hf := U.offset ht hδ hw ha hl hl' hu hs hr
  have hg := U.rev.offset ht hδ hw hb hl hl' hu hs hr
  refine ⟨fun x => (U.f (x,a.2)).1,fun y => (U.g (y,b.2)).1,fun x y =>
    ⟨U.cross hL hδ hd hg x y,?_⟩⟩
  change A.d x (U.g (y,b.2)).1 ≤ (1+δ)*(B.d (U.f (x,a.2)).1 y + δ)
  rw [A.d_comm,B.d_comm]
  exact U.rev.cross hL hδ hd hf y x

end RealFactor

end Paper
end AncientKRF
end
