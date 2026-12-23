import KRFSphere.DbarChain

/-! # A two-chart description of sections and (0,1)-forms -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {f : ℂ → F}

variable {m : ℂ → ℂ} {u v g : ℂ → F}

/-- A holomorphic transition multiplier extending to the chart origin.
The other chart uses the same rule in reverse. -/
structure Weight (m : ℂ → ℂ) : Prop where
  hol : Differentiable ℂ m
  inverse : ∀ z, z ≠ 0 → m z * m (invChart z) = 1

def formWeight (m : ℂ → ℂ) (z : ℂ) := m z * conj (-(4/z^2))

def Matches (m : ℂ → ℂ) (u v : ℂ → F) : Prop :=
  ∀ z, z ≠ 0 → v z = m z • u (invChart z)

theorem Weight.form_inverse (hm : Weight m) {z : ℂ} (hz : z ≠ 0) :
    formWeight m z * formWeight m (invChart z) = 1 := by
  have h : -(4/z^2) * -(4/(invChart z)^2) = 1 := by
    unfold invChart
    field_simp
  rw [formWeight,formWeight,mul_mul_mul_comm,hm.inverse _ hz,one_mul,← map_mul,h,map_one]

omit [CompleteSpace F] in
theorem Matches.flip (h : Matches m u v) (hi : ∀ z, z ≠ 0 → m z * m (invChart z) = 1) :
    Matches m v u := by
  intro z hz
  rw [h _ (invChart_ne hz),invChart_invChart hz,smul_smul,hi z hz,one_smul]

omit [CompleteSpace F] in
theorem Matches.add (h : Matches m u v) (h' : Matches m f g) :
    Matches m (u+f) (v+g) := by
  intro z hz
  rw [Pi.add_apply,Pi.add_apply,h z hz,h' z hz,smul_add]

omit [CompleteSpace F] in
theorem Matches.dbar (h : Matches m u v) (hm : Weight m) (hu : ContDiff ℝ ∞ u) :
    Matches (formWeight m) (dbar u) (dbar v) := by
  intro z hz
  have he : v =ᶠ[𝓝 z] m • (u ∘ invChart) := (eventually_ne_nhds hz).mono h
  have hd := hu.differentiable (by decide) (invChart z)
  have hi := invChart_hasDeriv hz
  have H : Dolbeault.dbar v z = Dolbeault.dbar (m • (u ∘ invChart)) z := by
    rw [Dolbeault.dbar,Dolbeault.dbar,he.fderiv_eq]
  rw [H,dbar_smul (hm.hol z) (hd.comp z hi.complexToReal_fderiv.differentiableAt),
    dbar_comp hi hd,smul_smul,formWeight]

theorem solve_piece (hm : Weight m) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ u v : ℂ → F, ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧ Matches m u v ∧
      dbar u = f ∧ dbar v 0 = 0 := by
  obtain ⟨g,hg,hc',he⟩ := extend_solve hf hc
  have hs : ContDiff ℝ ∞ m := (hm.hol.contDiff (n := ∞)).restrict_scalars ℝ
  refine ⟨solve f,m • g,smooth_solve hf hc,hs.smul hg,?_,dbar_solve hf hc,?_⟩
  · intro z hz
    exact congrArg (m z • ·) (he z hz)
  exact (complex_iff ((hs.smul hg).differentiable (by decide) 0)).mp
    ((hm.hol 0).smul hc')

end AncientKRF.Sphere.Dolbeault
end
