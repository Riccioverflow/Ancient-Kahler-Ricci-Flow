import KRFRank.SlowerWeight

/-! # Comparing the linearization on a whole fixed component in any dimension -/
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
    {κ : ℝ}
variable {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply



open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton


open DifferentialGeometry.Geometry.Operator



open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
variable [CompactSpace M] {a t : ℝ} {p : M} {hk : IsKahler G J}

theorem Weight.spin_angle {w z : TangentSpace I₁ p} {θ : ℝ} (hz : Weight G p z a)
    (hs : gradientRicciSoliton G f 1) (hp : gradFun G f p = 0)
    (hw : spin (E := Eu) hk f p t w = Real.cos θ • (w:Eu) + Real.sin θ • (J p w : Eu))
    (hne : G.inner p w z ≠ 0) : Real.cos (a*t - θ) = 1 := by
  have he (v : TangentSpace I₁ p) (hv : Weight G p v a) :
      Real.cos (a*t - θ)*G.inner p w v + Real.sin (a*t - θ)*G.inner p w (J p v) =
        G.inner p w v := by
    let H (x : M) (u v : Eu) := G.inner x u v
    have h : H (action hk f t p) (spin (E := Eu) hk f p t w)
        (spin (E := Eu) hk f p t v) = H p w v := action_isometry hk hs t p w v
    have h₁ : (spin (E := Eu) hk f p t v : TangentSpace I₁ p) =
        Real.cos (a*t) • v + Real.sin (a*t) • J p v := hv.linearization hk hs hp t
    have h₂ : (spin (E := Eu) hk f p t w : TangentSpace I₁ p) =
        Real.cos θ • w + Real.sin θ • J p w := hw
    rw [action_fixed hk hp] at h
    change G.inner p (spin (E := Eu) hk f p t w) (spin (E := Eu) hk f p t v) = _ at h
    rw [h₁,h₂] at h
    simp only [H,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hk.orthogonal,
      Harnack.kahler_skew hk p w v] at h
    rw [Real.cos_sub,Real.sin_sub]
    linear_combination h
  have h := he _ (hz.rotate hk)
  rw [hk.square,map_neg,mul_neg,← sub_eq_add_neg] at h
  by_contra hn
  exact hne (circle_orthogonal (Real.sin_sq_add_cos_sq _) (he z hz) h hn)


variable [ConnectedSpace M] [NeZero n] {q : M}

theorem Weight.match_component {u : TangentSpace I₁ p} (hu : Weight G p u a)
    (h₁ : G.inner p u u = 1) (hb : StrictBK G J)
    (hs : gradientRicciSoliton G f 1) (hp : gradFun G f p = 0) (hq : gradFun G f q = 0)
    (hC : q ∈ fixedComponent (action hk f t) p) :
    ∃ (b : ℝ) (w : TangentSpace I₁ q), G.inner q w w = 1 ∧ Weight G q w b ∧
      Real.cos ((b-a)*t) = 1 := by
  let : NeZero (Module.finrank ℝ Eu) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hc : RiemannianMetricComplete G := by constructor; infer_instance
  have h : Rotates G J (action hk f t) p (Real.cos (a*t)) (Real.sin (a*t)) :=
    ⟨u,h₁,hu.linearization hk hs hp t⟩
  obtain ⟨w,hw,h'⟩ := h.component hc hk (action_isometry hk hs t) (action_fixed hk hp t) hC
  obtain ⟨e,d,he,hd⟩ := weight_basis hk hb q
  have hn : ∃ i, G.inner q w (e i) ≠ 0 := by
    by_contra! hn
    have hh : G.inner q w w = 0 := by
      conv_lhs => arg 2; rw [← e.sum_repr w]
      simp only [map_sum,map_smul,hn,smul_zero,Finset.sum_const_zero]
    exact zero_ne_one (hh.symm.trans hw)
  obtain ⟨i,hi⟩ := hn
  refine ⟨d i,e i,(he i i).trans (ite_eq_left rfl),hd i,?_⟩
  rw [sub_mul]
  exact (hd i).spin_angle (hk := hk) (t := t) (θ := a*t) hs hq h' hi

end Soliton
end AncientKRF
end
