module

public import CoreLean.RetainedTripleSetCubicLocality
public import CoreLean.ParamLocA

@[expose] public section

/-!
# `prop:parameter-field`(iv): the gradient on a component

The value of the trace gradient of the potential at a bond is the representative of the derivative of the potential
in the directions of the single forms at the bond (`gradRep`). If the variations of two potentials along the single
forms at the bonds starting in `C` agree near the given points, so do these derivatives, and the `C`-parts of the
supported gradients agree (`grad_formP_of_var`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SequenceOperators ConcretePairing PairConcrete
  MultiscaleAverages Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

omit [NeZero N] in
/-- A single form with a value in `𝔤^c` has its values in `𝔤^c`. -/
theorem single1_mem_lie (hG : G.LieInput) (μ : Fin 4) (z : Fine) {W : Mat} (hW : W ∈ G.lieC) :
    single1 μ z W ∈ lieForms (n := SequenceAverages.N0 S) hG := by
  intro ν x
  have h0 : (0 : Mat) ∈ G.lieC := (GaugeGroup.mem_lieCSubmodule hG).1 (Submodule.zero_mem _)
  unfold single1
  by_cases hν : ν = μ
  · subst hν
    by_cases hx : x = z
    · subst hx; simp only [Pi.single_eq_same]; exact hW
    · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hx]; exact h0
  · simp only [Pi.single_eq_of_ne hν, Pi.zero_apply]; exact h0

/-- The trace representative at a bond reads the functional at the single forms of the bond. -/
theorem gradRep_congr (hG : G.LieInput) {n : ℕ} [NeZero n] (a : ℂ) (μ : Fin 4) (x : Site n)
    (Λ₁ Λ₂ : Form1 N n →L[ℂ] ℂ) (h : ∀ W : GaugeGroup.lieCSubmodule hG, Λ₁ (single1 μ x W.val) = Λ₂ (single1 μ x W.val)) :
    gradRep a hG μ x Λ₁ = gradRep a hG μ x Λ₂ := by
  have e : (Λ₁ : Form1 N n →ₗ[ℂ] ℂ).comp
      ((LinearMap.single ℂ (fun _ : Fin 4 => Site n → Mat) μ).comp
        ((LinearMap.single ℂ (fun _ : Site n => Mat) x).comp (GaugeGroup.lieCSubmodule hG).subtype)) =
      (Λ₂ : Form1 N n →ₗ[ℂ] ℂ).comp
      ((LinearMap.single ℂ (fun _ : Fin 4 => Site n → Mat) μ).comp
        ((LinearMap.single ℂ (fun _ : Site n => Mat) x).comp (GaugeGroup.lieCSubmodule hG).subtype)) :=
    LinearMap.ext fun W => h W
  unfold gradRep
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [e]

/-- The projection onto the `𝔤^c`-valued forms fixes them. -/
theorem lieProj_of_mem (hG : G.LieInput) {A : Forms} (hA : A ∈ lieForms (n := SequenceAverages.N0 S) hG) :
    retainedLieProjection hG A = ⟨A, hA⟩ := by
  apply Subtype.ext
  funext μ z
  show (bondsOf Set.univ μ).indicator (fun y => piProj hG (A μ y)) z = A μ z
  rw [Set.indicator_of_mem (show z ∈ bondsOf Set.univ μ from ⟨trivial, trivial⟩)]
  exact RelativeAverage.piProj_self hG (hA μ z)

/-- **The `C`-parts of the supported gradients agree** where the variations of the potentials along the single forms
at the bonds starting in `C` agree. -/
theorem grad_formP_of_var (hG : G.LieInput) {Z C : Set Torus} (V V' : Cfg) (J J' : Forms)
    (op op' : RetainedTripleSetOperators (S := S) hG Z) (D D' : Forms → retainedTripleSetRows (S := S) Z → Mat)
    (X X' : retainedTripleFineSpace hG Z) (hD : AnalyticAt ℂ D X.val) (hD' : AnalyticAt ℂ D' X'.val)
    (hvar : ∀ (μ : Fin 4) (z : Fine) (W : Mat), S.ef z ∈ C → z ∈ bondsOf (S.ef ⁻¹' Z) μ → W ∈ G.lieC →
      (fun t : ℂ => retainedTripleSetPotential hG Z V J op D (X.val + t • single1 μ z W) -
        retainedTripleSetPotential hG Z V J op D X.val) =ᶠ[𝓝 0]
      fun t : ℂ => retainedTripleSetPotential hG Z V' J' op' D' (X'.val + t • single1 μ z W) -
        retainedTripleSetPotential hG Z V' J' op' D' X'.val) :
    formP C (retainedTripleSetGradient hG Z V' J' op' D' X').val =
      formP C (retainedTripleSetGradient hG Z V J op D X).val := by
  obtain ⟨f, hfd⟩ : ∃ f : lieForms (n := SequenceAverages.N0 S) hG → ℂ,
      f = fun B => retainedTripleSetPotential hG Z V J op D B.val := ⟨_, rfl⟩
  obtain ⟨f', hfd'⟩ : ∃ f : lieForms (n := SequenceAverages.N0 S) hG → ℂ,
      f = fun B => retainedTripleSetPotential hG Z V' J' op' D' B.val := ⟨_, rfl⟩
  have hXl := retainedTripleFineSpace_mem_lie hG Z X
  have hXl' := retainedTripleFineSpace_mem_lie hG Z X'
  obtain ⟨a, ha⟩ : ∃ a : lieForms (n := SequenceAverages.N0 S) hG, retainedLieProjection hG X.val = a := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a : lieForms (n := SequenceAverages.N0 S) hG, retainedLieProjection hG X'.val = a := ⟨_, rfl⟩
  have hav : a.val = X.val := by rw [← ha, lieProj_of_mem hG hXl]
  have hav' : a'.val = X'.val := by rw [← ha', lieProj_of_mem hG hXl']
  have hf : DifferentiableAt ℂ f a := by
    rw [hfd]
    exact (retainedTripleSet_potential_analytic hG Z V J op D a (by rw [hav]; exact hD)).differentiableAt
  have hf' : DifferentiableAt ℂ f' a' := by
    rw [hfd']
    exact (retainedTripleSet_potential_analytic hG Z V' J' op' D' a' (by rw [hav']; exact hD')).differentiableAt
  -- the derivatives along the single forms at the bonds starting in `C` agree
  have key : ∀ (μ : Fin 4) (z : Fine) (W : Mat) (hW : W ∈ G.lieC), S.ef z ∈ C → z ∈ bondsOf (S.ef ⁻¹' Z) μ →
      fderiv ℂ f a ⟨single1 μ z W, single1_mem_lie hG μ z hW⟩ =
        fderiv ℂ f' a' ⟨single1 μ z W, single1_mem_lie hG μ z hW⟩ := by
    intro μ z W hW hz hzb
    obtain ⟨e, he⟩ : ∃ e : lieForms (n := SequenceAverages.N0 S) hG, e = ⟨single1 μ z W, single1_mem_lie hG μ z hW⟩ :=
      ⟨_, rfl⟩
    rw [← he]
    have hline : ∀ (g : lieForms (n := SequenceAverages.N0 S) hG → ℂ) (b : lieForms (n := SequenceAverages.N0 S) hG),
        DifferentiableAt ℂ g b → HasDerivAt (fun t : ℂ => g (b + t • e)) (fderiv ℂ g b e) 0 := by
      intro g b hg
      have hl : HasDerivAt (fun t : ℂ => b + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const e).const_add b
      have hg0 : HasFDerivAt g (fderiv ℂ g b) (b + (0 : ℂ) • e) := by
        rw [zero_smul, add_zero]; exact hg.hasFDerivAt
      exact hg0.comp_hasDerivAt (0 : ℂ) hl
    have h1 := (hline f a hf).sub_const (f a)
    have h2 := (hline f' a' hf').sub_const (f' a')
    have hev : (fun t : ℂ => f (a + t • e) - f a) =ᶠ[𝓝 0] fun t : ℂ => f' (a' + t • e) - f' a' := by
      filter_upwards [hvar μ z W hz hzb hW] with t ht
      have e1 : (a + t • e).val = X.val + t • single1 μ z W := by rw [Submodule.coe_add, Submodule.coe_smul, hav, he]
      have e2 : (a' + t • e).val = X'.val + t • single1 μ z W := by
        rw [Submodule.coe_add, Submodule.coe_smul, hav', he]
      rw [hfd, hfd']
      simp only
      rw [e1, e2, hav, hav']
      exact ht
    exact (h1.congr_of_eventuallyEq hev.symm).unique h2
  -- the representatives agree at the bonds starting in `C`
  have hG1 : (retainedTripleSetGradient hG Z V J op D X).val =
      piF1 hG (S.ef ⁻¹' Z) (retainedPotentialGradient hG f a) := by
    rw [hfd, ← ha]; rfl
  have hG2 : (retainedTripleSetGradient hG Z V' J' op' D' X').val =
      piF1 hG (S.ef ⁻¹' Z) (retainedPotentialGradient hG f' a') := by
    rw [hfd', ← ha']; rfl
  rw [hG1, hG2]
  funext μ z
  by_cases hz : S.ef z ∈ C
  · simp only [formP, hz, ite_true]
    show (bondsOf (S.ef ⁻¹' Z) μ).indicator (fun y => piProj hG (retainedPotentialGradient hG f' a' μ y)) z =
      (bondsOf (S.ef ⁻¹' Z) μ).indicator (fun y => piProj hG (retainedPotentialGradient hG f a μ y)) z
    by_cases hb : z ∈ bondsOf (S.ef ⁻¹' Z) μ
    · have hR : retainedPotentialGradient hG f' a' μ z = retainedPotentialGradient hG f a μ z := by
        refine gradRep_congr hG (aC S) μ z _ _ fun W => ?_
        have hWl : W.val ∈ G.lieC := (GaugeGroup.mem_lieCSubmodule hG).1 W.2
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          lieProj_of_mem hG (single1_mem_lie hG μ z hWl)]
        exact (key μ z W.val hWl hz hb).symm
      rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb, hR]
    · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb]
  · simp only [formP, hz, ite_false]

end WalkFamilies
end CoreLean
