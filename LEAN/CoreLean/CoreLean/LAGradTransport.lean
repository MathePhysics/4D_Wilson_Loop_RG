module

public import CoreLean.ParamLocL
public import CoreLean.GridVWTerms
public import CoreLean.LAFieldCongrLocal
public import CoreLean.LASpaceTransport

@[expose] public section

/-! # The gradient of the potential of the triple under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps. The supported gradient of the potential of the
triple at a bond of `Z` is the trace representative of the derivative of the potential along the single forms at the
bond (`gradRep`), compressed to the bonds of `Z`. The representatives at a bond `(μ, z)` and at its image `(μ, τz)` agree
when the functionals agree on the single forms there (`gradRep_congr2`), and these are the derivatives at `0` of the
variations `t ↦ 𝖵(X + tδ_{μ,z}W) − 𝖵(X)` of the potentials, which are differentiable where the linearising steps are
analytic (`retainedTripleSet_potential_analytic`). So, when the variations at a supported form and at its transport
agree near `t = 0` for every bond of `Z` and every `W ∈ 𝔤^c`, the gradient at the transported form is the transported
gradient (`grad_transport_of_var`); both vanish off the bonds of `Z` and `Z'`, which correspond (`bondsOf_map_iff`).
* `gradRep_congr2`, `grad_transport_of_var`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal SequenceOperators SequenceIndex
  BlockFormDirichlet.LayerBump LatticePaths

/-- **The trace representatives at two bonds of two tori** agree when the functionals agree on the single forms. -/
theorem gradRep_congr2 {N : ℕ} [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {n n' : ℕ} [NeZero n] [NeZero n']
    (a : ℂ) (μ μ' : Fin 4) (x : Site n) (x' : Site n') (Λ₁ : Form1 N n →L[ℂ] ℂ) (Λ₂ : Form1 N n' →L[ℂ] ℂ)
    (h : ∀ W : GaugeGroup.lieCSubmodule hG, Λ₁ (single1 μ x W.val) = Λ₂ (single1 μ' x' W.val)) :
    gradRep a hG μ x Λ₁ = gradRep a hG μ' x' Λ₂ := by
  have e : (Λ₁ : Form1 N n →ₗ[ℂ] ℂ).comp
      ((LinearMap.single ℂ (fun _ : Fin 4 => Site n → Matrix (Fin N) (Fin N) ℂ) μ).comp
        ((LinearMap.single ℂ (fun _ : Site n => Matrix (Fin N) (Fin N) ℂ) x).comp (GaugeGroup.lieCSubmodule hG).subtype)) =
      (Λ₂ : Form1 N n' →ₗ[ℂ] ℂ).comp
      ((LinearMap.single ℂ (fun _ : Fin 4 => Site n' → Matrix (Fin N) (Fin N) ℂ) μ').comp
        ((LinearMap.single ℂ (fun _ : Site n' => Matrix (Fin N) (Fin N) ℂ) x').comp
          (GaugeGroup.lieCSubmodule hG).subtype)) :=
    LinearMap.ext fun W => h W
  unfold gradRep
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [e]

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}
  {Z : Set (Tor (ellT G.T.L G.T.mT))} {Z' : Set (Tor (ellT G.T'.L G.T'.mT))}

omit [NeZero N] in
lemma piF1_apply_mem (hG : GG.LieInput) {n : ℕ} {Ω : Set (Site n)} {A : Form1 N n} {μ : Fin 4} {x : Site n}
    (hx : x ∈ bondsOf Ω μ) : piF1 hG Ω A μ x = piProj hG (A μ x) :=
  Set.indicator_of_mem (f := fun x => piProj hG (A μ x)) hx

omit [NeZero N] in
lemma piF1_apply_nmem (hG : GG.LieInput) {n : ℕ} {Ω : Set (Site n)} {A : Form1 N n} {μ : Fin 4} {x : Site n}
    (hx : x ∉ bondsOf Ω μ) : piF1 hG Ω A μ x = 0 :=
  Set.indicator_of_notMem (f := fun x => piProj hG (A μ x)) hx

omit [NeZero N] in
lemma transportF1_apply_map {Y : Set (Site (SequenceAverages.N0 G.T))} {B : Form1 N (SequenceAverages.N0 G.T)}
    {μ : Fin 4} {x : Site (SequenceAverages.N0 G.T)} (hX : x ∈ G.X) (hY : x ∈ Y) :
    G.τ.transportF1 Y B (G.τ.σ μ) (G.τ.map x) = B μ x :=
  (congrFun (GridMap.transportF1_apply G.τ Y B μ) (G.τ.map x)).trans (G.τ.transportL_map_mem (B μ) hX hY)

omit [NeZero N] in
lemma transportF1_apply_nmem {Y : Set (Site (SequenceAverages.N0 G.T))} {B : Form1 N (SequenceAverages.N0 G.T)}
    {μ : Fin 4} {y : Site (SequenceAverages.N0 G.T')} (hy : ¬ ∃ x, x ∈ Y ∩ G.X ∧ G.τ.map x = y) :
    G.τ.transportF1 Y B μ y = 0 :=
  G.τ.transportL_nmem (B (G.τ.σ.symm μ)) hy

/-- **The gradient at a transported supported form is the transported gradient** (see the module documentation). -/
theorem grad_transport_of_var (hG : GG.LieInput) (hZX : G.T.ef ⁻¹' Z ⊆ G.X)
    (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z') (V : Config N (SequenceAverages.N0 G.T))
    (V' : Config N (SequenceAverages.N0 G.T')) (J : Form1 N (SequenceAverages.N0 G.T))
    (J' : Form1 N (SequenceAverages.N0 G.T')) (op : RetainedTripleSetOperators (S := G.T) hG Z)
    (op' : RetainedTripleSetOperators (S := G.T') hG Z')
    (D : Form1 N (SequenceAverages.N0 G.T) → retainedTripleSetRows (S := G.T) Z → Matrix (Fin N) (Fin N) ℂ)
    (D' : Form1 N (SequenceAverages.N0 G.T') → retainedTripleSetRows (S := G.T') Z' → Matrix (Fin N) (Fin N) ℂ)
    (X : retainedTripleFineSpace (S := G.T) hG Z) (hD : AnalyticAt ℂ D X.val)
    (hD' : AnalyticAt ℂ D' (spaceMap hG hZX hZZ X).val)
    (hvar : ∀ (μ : Fin 4) (z : Site (SequenceAverages.N0 G.T)) (W : Matrix (Fin N) (Fin N) ℂ),
      z ∈ bondsOf (G.T.ef ⁻¹' Z) μ → W ∈ GG.lieC →
      (fun t : ℂ => retainedTripleSetPotential (S := G.T) hG Z V J op D (X.val + t • single1 μ z W) -
        retainedTripleSetPotential (S := G.T) hG Z V J op D X.val) =ᶠ[𝓝 0]
      fun t : ℂ => retainedTripleSetPotential (S := G.T') hG Z' V' J' op' D'
          ((spaceMap hG hZX hZZ X).val + t • single1 (G.τ.σ μ) (G.τ.map z) W) -
        retainedTripleSetPotential (S := G.T') hG Z' V' J' op' D' (spaceMap hG hZX hZZ X).val) :
    retainedTripleSetGradient (S := G.T') hG Z' V' J' op' D' (spaceMap hG hZX hZZ X) =
      spaceMap hG hZX hZZ (retainedTripleSetGradient (S := G.T) hG Z V J op D X) := by
  classical
  set X' := spaceMap hG hZX hZZ X
  obtain ⟨f, hfd⟩ : ∃ f : lieForms (n := SequenceAverages.N0 G.T) hG → ℂ,
      f = fun B => retainedTripleSetPotential (S := G.T) hG Z V J op D B.val := ⟨_, rfl⟩
  obtain ⟨f', hfd'⟩ : ∃ f : lieForms (n := SequenceAverages.N0 G.T') hG → ℂ,
      f = fun B => retainedTripleSetPotential (S := G.T') hG Z' V' J' op' D' B.val := ⟨_, rfl⟩
  have hXl := retainedTripleFineSpace_mem_lie (S := G.T) hG Z X
  have hXl' := retainedTripleFineSpace_mem_lie (S := G.T') hG Z' X'
  obtain ⟨a, ha⟩ : ∃ a : lieForms (n := SequenceAverages.N0 G.T) hG,
      retainedLieProjection (S := G.T) hG X.val = a := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a : lieForms (n := SequenceAverages.N0 G.T') hG,
      retainedLieProjection (S := G.T') hG X'.val = a := ⟨_, rfl⟩
  have hav : a.val = X.val := by rw [← ha, WalkFamilies.lieProj_of_mem (S := G.T) hG hXl]
  have hav' : a'.val = X'.val := by rw [← ha', WalkFamilies.lieProj_of_mem (S := G.T') hG hXl']
  have hf : DifferentiableAt ℂ f a := by
    rw [hfd]
    exact (retainedTripleSet_potential_analytic (S := G.T) hG Z V J op D a (by rw [hav]; exact hD)).differentiableAt
  have hf' : DifferentiableAt ℂ f' a' := by
    rw [hfd']
    exact (retainedTripleSet_potential_analytic (S := G.T') hG Z' V' J' op' D' a'
      (by rw [hav']; exact hD')).differentiableAt
  -- the derivatives along the single forms at a bond of `Z` and at its image agree
  have key : ∀ (μ : Fin 4) (z : Site (SequenceAverages.N0 G.T)) (W : Matrix (Fin N) (Fin N) ℂ) (hW : W ∈ GG.lieC),
      z ∈ bondsOf (G.T.ef ⁻¹' Z) μ →
      fderiv ℂ f a ⟨single1 μ z W, WalkFamilies.single1_mem_lie (S := G.T) hG μ z hW⟩ =
        fderiv ℂ f' a' ⟨single1 (G.τ.σ μ) (G.τ.map z) W, WalkFamilies.single1_mem_lie (S := G.T') hG (G.τ.σ μ) _ hW⟩ := by
    intro μ z W hW hzb
    obtain ⟨e, he⟩ : ∃ e : lieForms (n := SequenceAverages.N0 G.T) hG,
        e = ⟨single1 μ z W, WalkFamilies.single1_mem_lie (S := G.T) hG μ z hW⟩ := ⟨_, rfl⟩
    obtain ⟨e', he'⟩ : ∃ e : lieForms (n := SequenceAverages.N0 G.T') hG,
        e = ⟨single1 (G.τ.σ μ) (G.τ.map z) W, WalkFamilies.single1_mem_lie (S := G.T') hG (G.τ.σ μ) _ hW⟩ := ⟨_, rfl⟩
    rw [← he, ← he']
    have hline : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : E → ℂ) (b e : E),
        DifferentiableAt ℂ g b → HasDerivAt (fun t : ℂ => g (b + t • e)) (fderiv ℂ g b e) 0 := by
      intro E _ _ g b e hg
      have hl : HasDerivAt (fun t : ℂ => b + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const e).const_add b
      have hg0 : HasFDerivAt g (fderiv ℂ g b) (b + (0 : ℂ) • e) := by
        rw [zero_smul, add_zero]; exact hg.hasFDerivAt
      exact hg0.comp_hasDerivAt (0 : ℂ) hl
    have h1 := (hline f a e hf).sub_const (f a)
    have h2 := (hline f' a' e' hf').sub_const (f' a')
    have hev : (fun t : ℂ => f (a + t • e) - f a) =ᶠ[𝓝 0] fun t : ℂ => f' (a' + t • e') - f' a' := by
      filter_upwards [hvar μ z W hzb hW] with t ht
      have e1 : (a + t • e).val = X.val + t • single1 μ z W := by rw [Submodule.coe_add, Submodule.coe_smul, hav, he]
      have e2 : (a' + t • e').val = X'.val + t • single1 (G.τ.σ μ) (G.τ.map z) W := by
        rw [Submodule.coe_add, Submodule.coe_smul, hav', he']
      rw [hfd, hfd']
      simp only
      rw [e1, e2, hav, hav']
      exact ht
    exact (h1.congr_of_eventuallyEq hev.symm).unique h2
  -- the supported gradients as compressions of the representatives
  have hG1 : (retainedTripleSetGradient (S := G.T) hG Z V J op D X).val =
      piF1 hG (G.T.ef ⁻¹' Z) (retainedPotentialGradient (S := G.T) hG f a) := by
    rw [hfd, ← ha]; rfl
  have hG2 : (retainedTripleSetGradient (S := G.T') hG Z' V' J' op' D' X').val =
      piF1 hG (G.T'.ef ⁻¹' Z') (retainedPotentialGradient (S := G.T') hG f' a') := by
    rw [hfd', ← ha']; rfl
  apply Subtype.ext
  rw [hG2, spaceMap_val, hG1]
  set P := retainedPotentialGradient (S := G.T) hG f a with hP
  set P' := retainedPotentialGradient (S := G.T') hG f' a' with hP'
  funext μ' y
  obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ'
  by_cases hex : ∃ x, x ∈ G.T.ef ⁻¹' Z ∩ G.X ∧ G.τ.map x = y
  · obtain ⟨x, ⟨hxZ, hxX⟩, rfl⟩ := hex
    rw [transportF1_apply_map hxX hxZ]
    by_cases hb : x ∈ bondsOf (G.T.ef ⁻¹' Z) μ
    · have hval : P' (G.τ.σ μ) (G.τ.map x) = P μ x := by
        rw [hP, hP']
        unfold retainedPotentialGradient
        rw [G.aC_eq]
        refine gradRep_congr2 hG _ (G.τ.σ μ) μ (G.τ.map x) x _ _ fun W => ?_
        have hWl : W.val ∈ GG.lieC := (GaugeGroup.mem_lieCSubmodule hG).1 W.2
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          WalkFamilies.lieProj_of_mem (S := G.T') hG (WalkFamilies.single1_mem_lie (S := G.T') hG (G.τ.σ μ) _ hWl),
          WalkFamilies.lieProj_of_mem (S := G.T) hG (WalkFamilies.single1_mem_lie (S := G.T) hG μ x hWl)]
        exact (key μ x W.val hWl hb).symm
      rw [piF1_apply_mem hG ((bondsOf_map_iff hZX hZZ hxX μ).2 hb), piF1_apply_mem hG hb, hval]
    · rw [piF1_apply_nmem hG (fun h => hb ((bondsOf_map_iff hZX hZZ hxX μ).1 h)), piF1_apply_nmem hG hb]
  · rw [transportF1_apply_nmem hex]
    refine piF1_apply_nmem hG fun hb => ?_
    obtain ⟨x, hxZ, hxy⟩ := exists_of_mem_Z' hZZ hb.1
    exact hex ⟨x, ⟨hxZ, hZX hxZ⟩, hxy⟩

end WGrid
end GridMaps
end CoreLean
