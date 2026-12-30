module

public import CoreLean.ParamOneCritical
public import CoreLean.WilsonLoop.Core.FixedPointPair
public import CoreLean.WilsonLoop.Core.LocalisationFamilies

/-!
# The field with a source at the parameters one

The third field of the chain is the function `𝓗_𝔧(s; 𝔟)`, in which the source `G̃(s)𝐉` of the
fixed-point map is replaced by `G̃(s)𝔧` (Core, `def:chain-fields`).  At the parameters `(1, …, 1)`
the operators with parameters are the operators, and `𝓗_𝔧(1; 𝔟)` is the function `𝓗(𝔟; G̃𝔧)` of the
pair of the configuration and its current (Core, `def:operator-triple`), with the Dirichlet domain
of the families.  `Core/ParameterFieldAtOne.lean` has this for the source `G̃𝐉`.

## Main statements

* `IsLinearisingOn.fixedMap_eq`: the fixed-point map is the same for two linearising maps.
* `tripleSolCan_eq_retainedNestedDirichletSolution`: the function of the operators on a larger set
  of rows is `𝓗(𝔟; f)`, for every small source `f`.
* `ParameterFamilies.sourceSolution_congr_of_enl_subset`: the function with a source reads the
  quadruple on every set which contains the sites of the walks.
* `ParameterFamilies.sourceSolution_one_eq`: `𝓗_𝔧(1; 𝔟) = 𝓗(𝔟; G̃𝔧)` for small `𝔟` and `G̃𝔧`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators MultiscaleAverages
  BlockFormDirichlet RetainedGauge WalkLocal PairConcrete SFBounds BlockFormDirichlet.LayerBump
  SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}
  {Ω Z : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "Lie" => lieForms (n := SequenceAverages.N0 S) hG
local notation "n[" U "," A "]" => landauFieldNorm U (fun _ ↦ 1) A

/-- **The fixed-point map reads the linearising map near the sum `A + B`** (Core, `prop:linearising`,
`eq:fixed-point-maps`): two linearising maps of a pair agree on the smaller ball, and so do the maps
`Φ₀` which are formed with them. -/
theorem IsLinearisingOn.fixedMap_eq {J A B : Forms} {r r' : ℝ} {C C' : Forms → Rows}
    (hC : IsLinearisingOn hG Ω U J r C) (hC' : IsLinearisingOn hG Ω U J r' C')
    (hA : piF1 hG (S.ef ⁻¹' Ω) A = A) (hB : piF1 hG (S.ef ⁻¹' Ω) B = B)
    (hlt : landauValueNorm (fun _ ↦ 1) (-1) (A + B) < min r r') (f : Forms) :
    retainedNestedDirichletFixedMap hG Ω U J C B f A =
      retainedNestedDirichletFixedMap hG Ω U J C' B f A := by
  have hl : A + B ∈ lieForms hG := by
    rw [show A + B = piF1 hG (S.ef ⁻¹' Ω) (A + B) by rw [map_add, hA, hB]]
    exact QLieC.piF1_mem hG _ _
  suffices hgrad : retainedNestedDirichletGradient hG Ω U J C (A + B) =
      retainedNestedDirichletGradient hG Ω U J C' (A + B) by
    unfold retainedNestedDirichletFixedMap
    rw [hgrad]
  unfold retainedNestedDirichletGradient retainedPotentialGradient
  refine congrArg _ (funext fun i ↦ funext fun x ↦ ?_)
  rw [Filter.EventuallyEq.fderiv_eq]
  have hcont : Continuous fun X : Lie ↦ landauValueNorm (S := S) (fun _ ↦ 1) (-1) X.val :=
    (continuous_landauValueNorm _ _).comp continuous_subtype_val
  filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds
    (show landauValueNorm (S := S) (fun _ ↦ 1) (-1) (retainedLieProjection hG (A + B)).val <
      min r r' by rwa [retainedLieProjection_self hG ⟨_, hl⟩])] with X hX
  unfold retainedPotential
  simp only [Vpot, hC.eqOn hC' (Set.mem_ofPred.2 (le_of_lt hX))]

/-- The fixed-point map of the operators of a pair is the map `Φ₀` of this pair, for every source
(Core, `eq:fixed-point-maps`, `eq:triple-map`). -/
theorem retainedTripleFixedMap_background (J : Forms) (C : Forms → Rows)
    (B f A : retainedTripleFineSpace hG Ω) :
    (retainedTripleFixedMap hG Ω U J (retainedBackgroundTripleOperators hG Ω U J) C B f A).val =
      retainedNestedDirichletFixedMap hG Ω U J C B.val f.val A.val := by
  set bg := retainedBackgroundTripleOperators hG Ω U J
  have hsum : (⟨(A + B).val, retainedTripleFineSpace_mem_lie hG Ω (A + B)⟩ : Lie) =
      retainedLieProjection hG (A.val + B.val) :=
    (retainedLieProjection_self hG
      (⟨(A + B).val, retainedTripleFineSpace_mem_lie hG Ω (A + B)⟩ : Lie)).symm
  have hgrad : (retainedTripleGradient hG Ω U J bg C (A + B)).val =
      retainedNestedDirichletGradient hG Ω U J C (A.val + B.val) := by
    unfold retainedTripleGradient retainedNestedDirichletGradient retainedTriplePotential
      retainedPotential
    simp only [bg, retained_background_triple_lift]
    rfl
  have hgr (X : retainedTripleFineSpace hG Ω) :
      (bg.green X).val = retainedSecondProjectedGreen hG Ω U J X.val := by
    conv_lhs => rw [← compress_self X]
    exact retained_background_triple_green hG Ω U J X.val
  unfold retainedTripleFixedMap retainedNestedDirichletFixedMap
  simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_neg]
  rw [retained_background_triple_green, hgr, hgrad,
    retained_background_triple_quadratic_eq hG U J bg (retained_background_triple_lift hG Ω U J)]

section Triple

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {q₀ : E}
  {V : E → Config N (SequenceAverages.N0 S)}
  {s : E → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
    Form1 N (SequenceAverages.N0 S))}
  {opF : E → RetainedTripleSetOperators hG Z} {β B θ γ c₄ κ κ' a₅ C₇ : ℝ}
  {D : E × retainedTripleFineSpace hG Z →
    (retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ)}

/-- **The function of the operators on the rows of a larger set is `𝓗(μ; f)`** (Core,
`prop:triple-fixed-points`, `def:operator-triple`): let the operators on the rows of `Z`, where `Z`
contains the sites of `Ω` and the first ends of its layer bonds, be the operators `H`, `H₀`, `G̃` of
the pair of `V` and its current.  Then for the data `ν` and a source `f` on `Ω`, both small, the
function of these operators is `𝓗(μ; f)` for the fixed point of the pair, where `μ` are the rows `ν`
on the layer bonds of `Ω`.  The bounds ask that the fixed point on `Z` lies in the ball of the pair.
-/
theorem tripleSolCan_eq_retainedNestedDirichletSolution (hWide : S.IsWide Ω)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hZ : S.ef ⁻¹' Ω ⊆ S.ef ⁻¹' Z) (hRows : ∀ c ∈ retainedLayerBonds S Ω, c.1.2.1 ∈ Z)
    (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s opF β B θ γ c₄ κ κ' a₅ C₇ D)
    (hH : ∀ ν : (retainedTripleSetRows (S := S) Z → Mat), ((opF q₀).H ν).val =
      retainedLinearisingHpi hG Ω (V q₀) (current (aC S) hG (V q₀)) (rowsTo hRows ν))
    (hGr : ∀ X : Forms, ((opF q₀).green (retainedTripleCompress hG Z X)).val =
      retainedSecondProjectedGreen hG Ω (V q₀) (current (aC S) hG (V q₀)) X)
    (hs : retainedTripleSource (V q₀) (s q₀) = current (aC S) hG (V q₀))
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG (V q₀) α₀ a₄ B_H C₆ Ω)
    {a : ℝ} {C : Forms → Rows} {F : Forms → Forms → Forms}
    (hF : IsFixedPointPair hG Ω (V q₀) (current (aC S) hG (V q₀)) a C F)
    (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B)
    (ν : (retainedTripleSetRows (S := S) Z → Mat)) {μ : LBond S → Mat}
    (hH₀ : ((opF q₀).H₀ ν).val = dirichletH0 hG Ω (V q₀) μ)
    (f : retainedTripleFineSpace hG Z) (hfΩ : piF1 hG (S.ef ⁻¹' Ω) f.val = f.val)
    (hB5 : n[V q₀, ((opF q₀).H₀ ν).val] ≤ min a₅ a) (hf5 : n[V q₀, f.val] ≤ min a₅ a / 4)
    (hbud : 2 * n[V q₀, f.val] + C₇ * (γ * n[V q₀, ((opF q₀).H₀ ν).val] +
      n[V q₀, ((opF q₀).H₀ ν).val] ^ 2) ≤ a)
    (hbud' : 2 * n[V q₀, f.val] + C₇ * (γ * n[V q₀, ((opF q₀).H₀ ν).val] +
      n[V q₀, ((opF q₀).H₀ ν).val] ^ 2) + n[V q₀, ((opF q₀).H₀ ν).val] <
        retainedLinearisingRadius S.L c₄ κ κ' B)
    (hbud₄ : 2 * n[V q₀, f.val] + C₇ * (γ * n[V q₀, ((opF q₀).H₀ ν).val] +
      n[V q₀, ((opF q₀).H₀ ν).val] ^ 2) + n[V q₀, ((opF q₀).H₀ ν).val] ≤ a₄) :
    (tripleSolCan hG Z (V q₀) (s q₀) (opF q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ ν f).val =
      retainedNestedDirichletSolution hG Ω (V q₀) (current (aC S) hG (V q₀)) C F μ f.val := by
  obtain ⟨J, hJ⟩ : ∃ J, J = current (aC S) hG (V q₀) := ⟨_, rfl⟩
  have h2a := d.argument_small
  have hd := d.linearising.isLinearisingOn
  obtain ⟨⟨r₀, hr₀, hC⟩, hF'⟩ := hF
  obtain ⟨hB5, hBa⟩ := le_min_iff.1 hB5
  have hfa : n[V q₀, f.val] ≤ a / 4 := hf5.trans (by linarith only [min_le_right a₅ a])
  replace hf5 : n[V q₀, f.val] ≤ a₅ / 4 := hf5.trans (by linarith only [min_le_left a₅ a])
  rw [← hJ] at hF' hC hd hH hGr hs ⊢
  obtain ⟨-, hFfix, hFbd⟩ := WalkFamilies.tripleFcan_spec hFP ha₅ h4 hB5 hf5
  obtain ⟨a₃, ha₃⟩ : ∃ a₃, a₃ = retainedLinearisingRadius S.L c₄ κ κ' B := ⟨_, rfl⟩
  obtain ⟨Bz, hBz⟩ : ∃ Bz, Bz = (opF q₀).H₀ ν := ⟨_, rfl⟩
  obtain ⟨Fz, hFz⟩ : ∃ Fz, Fz = tripleFcan hG Z (V q₀) (s q₀) (opF q₀)
    (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ ((opF q₀).H₀ ν) f := ⟨_, rfl⟩
  rw [← hFz] at hFfix hFbd
  rw [← hBz] at hFfix hFbd hBa hB5 hbud hbud' hbud₄ hH₀
  have hFa : n[V q₀, Fz.val] ≤ a := hFbd.trans hbud
  have hsum : n[V q₀, (Fz + Bz).val] ≤ n[V q₀, Fz.val] + n[V q₀, Bz.val] := by
    rw [Submodule.coe_add]
    exact landauFieldNorm_add_le (V q₀) (fun _ ↦ 1) (fun _ ↦ zero_le_one) Fz.val Bz.val
  have hAB : n[V q₀, (Fz + Bz).val] < min (retainedLinearisingRadius S.L c₄ κ κ' B)
      (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B) :=
    lt_min (hsum.trans_lt (by linarith only [hFbd, hbud']))
      (hsum.trans_lt (by
        have h₁ : 0 ≤ n[V q₀, Fz.val] := landauFieldNorm_nonneg _ _ (fun _ ↦ zero_le_one) _
        have h₂ : 0 ≤ n[V q₀, Bz.val] := landauFieldNorm_nonneg _ _ (fun _ ↦ zero_le_one) _
        linarith only [hFbd, hbud₄, h2a, h₁, h₂]))
  have hv : landauValueNorm (fun _ ↦ 1) (-1) (Fz.val + Bz.val) <
      min r₀ (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B) :=
    lt_min ((landauValueNorm_add_le_of_landauFieldNorm_le hFa hBa).trans_lt hr₀)
      ((le_max_left _ _ : _ ≤ n[V q₀, (Fz + Bz).val]).trans_lt (lt_min_iff.1 hAB).2)
  -- the fields are forms on `Ω`
  have hmem {X : Forms} (hX : piF1 hG (S.ef ⁻¹' Ω) X = X) : X ∈ retainedTripleFineSpace hG Ω :=
    hX ▸ (retainedTripleCompress hG Ω X).prop
  have hof {X : Forms} (hX : X ∈ retainedTripleFineSpace hG Ω) : piF1 hG (S.ef ⁻¹' Ω) X = X :=
    congrArg Subtype.val (compress_self ⟨X, hX⟩)
  have hGΩ (X : Forms) :
      retainedSecondProjectedGreen hG Ω (V q₀) J X ∈ retainedTripleFineSpace hG Ω :=
    hmem (retainedDivergence_projected_green_support hG Ω (V q₀) J X).1
  have hBΩ : Bz.val ∈ retainedTripleFineSpace hG Ω := hmem (by
    rw [hH₀]
    exact piF1_idem hG _ _)
  have hfΩ' := hmem hfΩ
  have hgΩ (X : retainedTripleFineSpace hG Z) :
      ((opF q₀).green X).val ∈ retainedTripleFineSpace hG Ω := by
    rw [← compress_self X, hGr]
    exact hGΩ _
  have hFΩ : Fz.val ∈ retainedTripleFineSpace hG Ω := by
    have h := congrArg Subtype.val hFfix
    unfold tripleFixedMapCan at h
    simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_neg] at h
    rw [← h]
    exact (retainedTripleFineSpace hG Ω).sub_mem ((retainedTripleFineSpace hG Ω).add_mem
      ((retainedTripleFineSpace hG Ω).neg_mem hfΩ') (hgΩ _)) (hgΩ _)
  -- the fixed point on `Z` is that of the pair
  subst hJ
  have hfix := congrArg Subtype.val
    (zbridge_fixed hWide hRM hn hZ hRows hFP hH hGr hs d Bz f Fz hBΩ hfΩ' hFΩ hFfix hAB)
  rw [retainedTripleFixedMap_background, ← hC.fixedMap_eq hd (hof hFΩ) (hof hBΩ) hv] at hfix
  have hFF : Fz.val = F Bz.val f.val :=
    (hF' Bz.val f.val (hof hBΩ) hfΩ hBa hfa).2.2.2 _ (hof hFΩ) hFa hfix
  have hDeq : rowsTo hRows (tripleDcan hG Z (V q₀) (opF q₀)
      (retainedLinearisingRadius S.L c₄ κ κ' B) (retainedTripleCompress hG Z (Fz + Bz).val)) =
      d.D (Fz + Bz).val :=
    (zbridge_near hWide hRM hn hZ hRows hFP hH d
      ⟨(Fz + Bz).val, retainedTripleFineSpace_mem_lie hG Z (Fz + Bz)⟩ hAB).self_of_nhds
  unfold tripleSolCan retainedNestedDirichletSolution retainedNestedDirichletTransform
  dsimp only
  rw [← hFz, ← hBz, ← hH₀, ← hFF, Submodule.coe_sub, hH, hDeq, Submodule.coe_add,
    hC.eqOn hd (Set.mem_ofPred.2 hv.le)]

end Triple

end CoreLean.RetainedVariational

namespace CoreLean.WilsonLoop.ParameterFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies
  RetainedVariational RetainedUnit SequenceOperators BlockFormDirichlet PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}
  {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))}
  {σ : Finset (Tor (ellT T.L T.mT))} {Φ : Quad T N}
  {𝔧 : Form1 N (SequenceAverages.N0 T)} {𝔟 : LBond T → Matrix (Fin N) (Fin N) ℂ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- At the parameters one the operator `G̃(1)` on the forms on `Z(σ)` is `G̃` (Core,
`def:parameter-operators`), if `σ` is the set of all cubes which carry a parameter. -/
theorem green_one_eq
    (hσ : (σ : Set (Tor (ellT T.L T.mT))) = WalkFamilies.paramCubes (S := T) m n Yc)
    (h : E.IsDefinedAt Yc σ (fun _ ↦ 1) Φ) (hex : E.ExpandsAt Φ)
    (hJ : Φ.J = current (aC T) hG Φ.U) (X : Form1 N (SequenceAverages.N0 T)) :
    ((E.operators Yc σ (fun _ ↦ 1) Φ).green
      (retainedTripleCompress hG (ZSigma E.hD m n Yc σ) X)).val =
        retainedSecondProjectedGreen hG E.ΩD Φ.U (current (aC T) hG Φ.U) X := by
  have hs1 : ∀ c ∈ WalkFamilies.paramCubes (S := T) m n Yc,
      extendParam σ (fun _ ↦ (1 : ℂ)) c = 1 := fun c hc ↦ by
    have hc' : c ∈ σ := by rwa [← Finset.mem_coe, hσ]
    simp only [extendParam, dite_eq_left hc']
  have hZ : T.ef ⁻¹' E.ΩD ⊆ T.ef ⁻¹' (ZSigma E.hD m n Yc (σ : Set (Tor (ellT T.L T.mT)))) := by
    rw [hσ]; exact ef_preimage_ZSigma_all E.hD m n Yc
  obtain ⟨-, -, -, hexpT, hTid⟩ := hex
  refine (h.green_apply _).trans ?_
  rw [opParam_of_one E.le_top hs1 E.ωT E.KT Φ _ hexpT]
  change gtD hG (T.ef ⁻¹' E.ΩD) Φ (fSource Φ.U
    (0, 0, (retainedTripleCompress hG (ZSigma E.hD m n Yc (σ : Set _)) X).val)) = _
  have hf : fSource Φ.U
      (0, 0, (retainedTripleCompress hG (ZSigma E.hD m n Yc (σ : Set _)) X).val) =
        piF1 hG (T.ef ⁻¹' (ZSigma E.hD m n Yc (σ : Set _))) X := by
    simp only [fSource, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, map_zero, zero_add]
    rfl
  rw [hf, hTid, hJ, ← retained_nested_projected_green_compress hG E.ΩD _ _ (piF1 hG _ X),
    piF1_piF1_sub (hG := hG) hZ X, retained_nested_projected_green_compress]

section Locality

variable {s : Tor (ellT T.L T.mT) → ℂ} {Φ' : Quad T N} {Wp : Set (Site (SequenceAverages.N0 T))}
  (hW : ∀ q : Cube T E.hM E.hR, (toDomainsDirichlet T E.hM E.hR E.hD).InD q → ∀ r ≤ E.RW,
    enl q (r + 9) ⊆ Wp)

include hW

/-- The forms on `Z(σ)` live on every set which contains the enlarged cubes of the walks. -/
private theorem formP_latSupport (A : retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ)) :
    formP (latSupport T Wp) A.val = A.val := by
  funext μ x
  unfold formP
  split
  · rfl
  · next hx =>
    by_contra hA
    obtain ⟨q, hq, -, y, hy, hyx⟩ := space_ne_zero_mem A (Ne.symm hA)
    exact hx (hyx ▸ ef_mem_latSupport.2 (hW q hq 0 (Nat.zero_le _) (enl_mono q (by norm_num) hy)))

private theorem splitBy_latSupport : SplitBy (hD := E.hD) (RW := E.RW) (YSigma (S := T) m n Yc σ)
    (T.ef ⁻¹' latSupport T Wp) := fun q hq r hr _ ↦
  Or.inl fun _ hx ↦ ef_mem_latSupport.2 (hW q hq r hr hx)

/-- **The source term `G̃(s)𝔧` reads the quadruple on the sites of the walks** (Core,
`lem:walk-expansion-parameters`(ii), `prop:parameter-field`(iv)). -/
theorem force_congr_of_enl_subset (h : E.IsDefinedAt Yc σ s Φ) (h' : E.IsDefinedAt Yc σ s Φ')
    (hΦ : Φ.EqOn Φ' Wp) : E.force Yc σ s Φ 𝔧 = E.force Yc σ s Φ' 𝔧 := by
  have hpre : T.ef ⁻¹' latSupport T Wp = Wp := Set.ext fun _ ↦ ef_mem_latSupport
  refine Subtype.ext ?_
  rw [force, force, h.green_apply, h'.green_apply,
    ← formP_latSupport hW (retainedTripleCompress hG _ 𝔧), ← divP_zero_zero]
  exact opParam_congr_C E.famT _ _ (fun X f hX ↦ divP_rest_out E.β _ X hX f) E.le_top
    (splitBy_latSupport hW) (fun _ _ _ ↦ rfl) (hpre.symm ▸ hΦ)
    (fun i hi ↦ ⟨h.walk_subset i hi, h.adm.mono (h.walk_subset i hi)⟩)
    (fun i hi ↦ ⟨h'.walk_subset i hi, h'.adm.mono (h'.walk_subset i hi)⟩) _

/-- **The function with a source reads the quadruple on the sites of the walks** (Core,
`lem:walk-expansion-parameters`(ii), `prop:parameter-field`(iv), (vii)): it is the same for two
quadruples which agree on a set `W_p` which contains the enlarged cubes of the walks of the Dirichlet
domain (`ParameterFamilies.field_congr_of_enl_subset` for the source `G̃𝐉`). -/
theorem sourceSolution_congr_of_enl_subset (h : E.IsDefinedAt Yc σ s Φ)
    (h' : E.IsDefinedAt Yc σ s Φ') (hΦ : Φ.EqOn Φ' Wp) (h𝔟 : E.IsSmallSource Yc σ s Φ 1 𝔧 𝔟)
    (h𝔟' : E.IsSmallSource Yc σ s Φ' 1 𝔧 𝔟) :
    E.sourceSolution Yc σ s Φ 𝔧 𝔟 = E.sourceSolution Yc σ s Φ' 𝔧 𝔟 := by
  have hpre : T.ef ⁻¹' latSupport T Wp = Wp := Set.ext fun _ ↦ ef_mem_latSupport
  have hc := E.pf Yc σ h.cells Φ.U (fun c ↦ s c) _ h.lie h.skew
  rw [Quad.move_zero_eq] at hc
  have h4 := (hc h.adm fun c ↦ h.norm_lt c c.prop).2.2.2.2.2.2.1.2.2.2.1 (latSupport T Wp) Φ'.U
    (fun c ↦ s c) _ h'.lie h'.skew
  rw [Quad.move_zero_eq] at h4
  have h5 := h4 h'.adm (fun c ↦ h'.norm_lt c c.prop) (splitBy_latSupport hW) (hpre.symm ▸ hΦ)
    (fun _ _ _ ↦ rfl) (rowsOf _ 𝔟) (rowsOf _ 𝔟) (E.force Yc σ s Φ 𝔧) (E.force Yc σ s Φ' 𝔧)
    (fun c ↦ h𝔟.mem _ c.prop) (fun c ↦ h𝔟'.mem _ c.prop) (by simpa using h𝔟.le)
    (by simpa using h𝔟'.le) rfl (by rw [force_congr_of_enl_subset hW h h' hΦ])
  refine Subtype.ext ?_
  rw [← formP_latSupport hW (E.sourceSolution Yc σ s Φ 𝔧 𝔟),
    ← formP_latSupport hW (E.sourceSolution Yc σ s Φ' 𝔧 𝔟)]
  exact h5.symm

end Locality

/-- **The function with a source at the parameters one is `𝓗(𝔟; G̃𝔧)`** (Core, `def:chain-fields`,
`def:operator-triple`): let `σ` be the set of all cubes which carry a parameter for the centre
`Y_c`, and let the families expand the operators at the quadruple `Φ`, whose second entry is the
current of its configuration.  Then `𝓗_𝔧(1; 𝔟)` is the function `𝓗` of the pair with the Dirichlet
domain of the families, at the data `𝔟` and the source `G̃𝔧`, for every fixed point of the pair,
if `t`, a multiple of `‖𝔟‖ + ‖G̃𝔧‖`, is small for the balls of the families and of the pair.  The
condition on `t` depends on the numbers of the families and of the chart `d` of
`thm:critical`, and on the radius `a`, only. -/
theorem sourceSolution_one_eq (hκ : 0 < κ) (hmT : 2 ≤ T.mT) (hγ : 0 ≤ E.γ)
    (hσ : (σ : Set (Tor (ellT T.L T.mT))) = WalkFamilies.paramCubes (S := T) m n Yc)
    (h : E.IsDefinedAt Yc σ (fun _ ↦ 1) Φ) (hex : E.ExpandsAt Φ)
    (hJ : Φ.J = current (aC T) hG Φ.U) {α₀ a₄ B_H C₆ a : ℝ}
    (d : RetainedCriticalSolutionData hG Φ.U α₀ a₄ B_H C₆ E.ΩD)
    {C : Form1 N (SequenceAverages.N0 T) → retainedLayerBonds T E.ΩD → Mat}
    {F : Form1 N (SequenceAverages.N0 T) → Form1 N (SequenceAverages.N0 T) →
      Form1 N (SequenceAverages.N0 T)}
    (hF : IsFixedPointPair hG E.ΩD Φ.U (current (aC T) hG Φ.U) a C F)
    (hb : ∀ c, 𝔟 c ∈ G.lieC) {t : ℝ}
    (ht : E.C₁₉ * Real.exp (112 * κ) *
      (retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf _ 𝔟) +
        landauFieldNorm Φ.U (fun _ ↦ 1)
          (retainedSecondProjectedGreen hG E.ΩD Φ.U (current (aC T) hG Φ.U) 𝔧)) ≤ t)
    (hsmall : 4 * t + E.C₁₉ * Real.exp (112 * κ) *
      (5 * (T.L : ℝ) ^ 4 * (T.L : ℝ) ^ (2 * E.β) * E.γ * t + t ^ 2) ≤
        min (E.a₃ / 2) (min E.a₅ (min a a₄))) :
    (E.sourceSolution Yc σ (fun _ ↦ 1) Φ 𝔧 𝔟).val =
      retainedNestedDirichletSolution hG E.ΩD Φ.U (current (aC T) hG Φ.U) C F 𝔟
        (retainedSecondProjectedGreen hG E.ΩD Φ.U (current (aC T) hG Φ.U) 𝔧) := by
  have hGr₀ := green_one_eq hσ h hex hJ
  have hn₀ : ∀ X : Form1 N (SequenceAverages.N0 T), 0 ≤ landauFieldNorm Φ.U (fun _ ↦ 1) X :=
    landauFieldNorm_nonneg _ _ fun _ ↦ zero_le_one
  obtain ⟨U, v, hlie, hskew, rfl⟩ : ∃ (U : Config N (SequenceAverages.N0 T))
      (v : Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) ×
        Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T)),
      LieCQuad (S := T) G v ∧ (∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x) ∧ Φ = Quad.move (S := T) U v :=
    ⟨Φ.U, (0, Φ.K, Φ.ψ, Φ.p), h.lie, h.skew, (Quad.move_zero_eq Φ).symm⟩
  have hs1 : ∀ c ∈ WalkFamilies.paramCubes (S := T) m n Yc, extendParam σ (fun _ ↦ (1 : ℂ)) c = 1 := fun c hc ↦ by
    have hc' : c ∈ σ := by rwa [← Finset.mem_coe, hσ]
    simp only [extendParam, dite_eq_left hc']
  have hRM : 2 * T.L ≤ T.R * T.L ^ T.mM :=
    le_trans (by have := E.hR; omega) (Nat.le_mul_of_pos_right T.R (pow_pos T.Lpos T.mM))
  have hZ : T.ef ⁻¹' E.ΩD ⊆ T.ef ⁻¹' (ZSigma E.hD m n Yc (σ : Set (Tor (ellT T.L T.mT)))) := by
    rw [hσ]; exact ef_preimage_ZSigma_all E.hD m n Yc
  have hRows : ∀ c ∈ retainedLayerBonds T E.ΩD,
      c.1.2.1 ∈ ZSigma E.hD m n Yc (σ : Set (Tor (ellT T.L T.mT))) := by
    rw [hσ]; exact ZSigma_all_rows E.hD m n Yc
  obtain ⟨hexpH, hHid, ⟨I, hexp₀, hH₀id⟩, -, -⟩ := hex
  obtain ⟨⟨hopH, hopH₀, -, -⟩, -, -, -, -, -, -, -, hix, -⟩ :=
    E.pf Yc σ h.cells U (fun _ ↦ 1) v hlie hskew h.adm fun _ ↦ by
      rw [norm_one]; exact Real.one_lt_exp_iff.mpr hκ
  obtain ⟨B', c₄, κ₀, κ', C₇, ha₃, ha₅, h4, hC₇, hB'₀, hB'b, hC₇b, hH₀b, D, -, hFPD⟩ := hix
  -- the operators at the parameters one
  have hH (ν) : ((E.operators Yc σ (fun _ ↦ 1) (Quad.move U v)).H ν).val =
      retainedLinearisingHpi hG E.ΩD (Quad.move U v).U (current (aC T) hG (Quad.move U v).U)
        (rowsTo hRows ν) := by
    refine (hopH ν).trans ?_
    rw [opParam_of_one E.le_top hs1 E.ωH E.KH (Quad.move U v) _ hexpH]
    change hpiD hG (T.ef ⁻¹' E.ΩD) (Quad.move U v) (extRows _ ν) = _
    rw [hHid, hJ, ← dirichletHpi_extend_restrict, restrict_extRows hRows]
    rfl
  have hH₀ : ((E.operators Yc σ (fun _ ↦ 1) (Quad.move U v)).H₀ (rowsOf _ 𝔟)).val =
      dirichletH0 hG E.ΩD (Quad.move U v).U 𝔟 := by
    refine (hopH₀ _).trans ?_
    have hp : projD hG T (extRows (ZSigma E.hD m n Yc (σ : Set (Tor (ellT T.L T.mT))))
        (rowsOf _ 𝔟)) = extRows (ZSigma E.hD m n Yc (σ : Set (Tor (ellT T.L T.mT)))) (rowsOf _ 𝔟) := by
      funext c
      rw [projD_apply]
      unfold extRows
      split_ifs
      · exact RelativeAverage.piProj_self hG (hb _)
      · exact RelativeAverage.piProj_self hG (G.lieCSubmodule hG).zero_mem
    have hr : retainedLayerExtendL E.ΩD (retainedLayerRestrictL E.ΩD 𝔟) =
        retainedLayerExtendL E.ΩD (rowsTo hRows (rowsOf (ZSigma E.hD m n Yc σ) 𝔟)) := rfl
    rw [opParam_of_one E.le_top hs1 E.ω₀ E.K₀ (Quad.move U v) _ hexp₀,
      ← WalkLocal.dirichletH0_extend_restrict hG _ 𝔟, hr, ← restrict_extRows hRows,
      WalkLocal.dirichletH0_extend_restrict, hH₀id, hp]
    rfl
  have hGr := hGr₀
  -- the sizes
  obtain ⟨nb, hnb⟩ : ∃ x, x = retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1)
    (rowsOf _ 𝔟) := ⟨_, rfl⟩
  obtain ⟨nf, hnf⟩ : ∃ x, x = landauFieldNorm (Quad.move U v).U (fun _ ↦ 1)
    (retainedSecondProjectedGreen hG E.ΩD (Quad.move U v).U
      (current (aC T) hG (Quad.move U v).U) 𝔧) := ⟨_, rfl⟩
  obtain ⟨nB, hnB⟩ : ∃ x, x = landauFieldNorm (Quad.move U v).U (fun _ ↦ 1)
    ((E.operators Yc σ (fun _ ↦ 1) (Quad.move U v)).H₀ (rowsOf _ 𝔟)).val := ⟨_, rfl⟩
  have hBb := hH₀b (rowsOf _ 𝔟) fun c ↦ hb c.val
  have hnb₀ : 0 ≤ nb := hnb ▸ layerNorm_nonneg' _ _
  have hnf₀ : 0 ≤ nf := hnf ▸ hn₀ _
  have hnB₀ : 0 ≤ nB := hnB ▸ hn₀ _
  rw [← hnb, ← hnf] at ht
  replace hBb : nB ≤ B' * nb := by rw [hnB, hnb]; exact hBb
  obtain ⟨A, hA⟩ : ∃ A, A = E.C₁₉ * Real.exp (112 * κ) := ⟨_, rfl⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = 5 * (T.L : ℝ) ^ 4 * (T.L : ℝ) ^ (2 * E.β) * E.γ := ⟨_, rfl⟩
  have hΓ₀ : 0 ≤ Γ := hΓ ▸ mul_nonneg (by positivity) hγ
  have hB'A : B' ≤ A := by
    have hC₁₉ : 0 ≤ E.C₁₉ := (pos_of_mul_pos_left (hB'₀.trans_le hB'b) (Real.exp_pos _).le).le
    exact hA ▸ hB'b.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by linarith only [hκ])) hC₁₉)
  have h1A : 1 ≤ A := hC₇.trans (hA ▸ hC₇b)
  rw [← hA, ← hΓ] at hsmall
  rw [← hA] at ht
  have hnft : nf ≤ t := by
    have := mul_le_mul h1A (le_add_of_nonneg_left hnb₀ : nf ≤ nb + nf) hnf₀ (by linarith only [h1A])
    linarith only [this, ht]
  have hnBt : nB ≤ t := by
    have h₁ := mul_le_mul_of_nonneg_right hB'A hnb₀
    have h₂ := mul_nonneg (zero_le_one.trans h1A) hnf₀
    linarith only [hBb, h₁, h₂, ht, mul_add A nb nf]
  have ht₀ : 0 ≤ t := hnf₀.trans hnft
  have hquad : C₇ * (Γ * nB + nB ^ 2) ≤ A * (Γ * t + t ^ 2) :=
    mul_le_mul (hA ▸ hC₇b) (add_le_add (mul_le_mul_of_nonneg_left hnBt hΓ₀)
      (pow_le_pow_left₀ hnB₀ hnBt 2)) (by positivity) (by linarith only [h1A])
  have hq₀ : 0 ≤ A * (Γ * t + t ^ 2) :=
    mul_nonneg (zero_le_one.trans h1A) (add_nonneg (mul_nonneg hΓ₀ ht₀) (sq_nonneg t))
  have hs₁ := hsmall.trans (min_le_left _ _)
  have hs₂ := hsmall.trans (min_le_right _ _)
  have hs₃ := (hs₂.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hs₄ := (hs₂.trans (min_le_right _ _)).trans (min_le_right _ _)
  replace hs₂ := le_min (hs₂.trans (min_le_left _ _)) hs₃
  have ha₃₀ : 0 < E.a₃ := (mul_pos zero_lt_four ha₅).trans_le h4
  have key := tripleSolCan_eq_retainedNestedDirichletSolution (E := ℂ) (q₀ := 0)
    (V := fun _ ↦ (Quad.move U v).U)
    (s := fun _ ↦ ((Quad.move U v).K, (Quad.move U v).ψ, (Quad.move U v).p))
    (opF := fun _ ↦ E.operators Yc σ (fun _ ↦ 1) (Quad.move U v)) (Fact.out : T.IsWide E.ΩD) hRM
    (nn_ge_of T T.three_le_L hmT) hZ hRows hFPD hH hGr hJ d hF ha₅ (h4.trans_eq ha₃) (rowsOf _ 𝔟) hH₀
    (E.force Yc σ (fun _ ↦ 1) (Quad.move U v) 𝔧)
    (by rw [force, hGr]; exact (retainedDivergence_projected_green_support hG E.ΩD _ _ _).1)
    (by rw [← hnB]; linarith only [hnBt, hs₂, hq₀, ht₀])
    (by rw [force, hGr, ← hnf]; linarith only [hnft, hs₂, hq₀])
    (by rw [force, hGr, ← hnf, ← hnB, ← hΓ]; linarith only [hnft, hquad, hs₃, ht₀])
    (by
      rw [force, hGr, ← hnf, ← hnB, ← hΓ, ← ha₃]
      linarith only [hnft, hnBt, hquad, hs₁, ha₃₀, ht₀])
    (by rw [force, hGr, ← hnf, ← hnB, ← hΓ]; linarith only [hnft, hnBt, hquad, hs₄, ht₀])
  rw [← ha₃] at key
  refine Eq.trans ?_ (key.trans ?_)
  · rfl
  · rw [force, hGr]

end CoreLean.WilsonLoop.ParameterFamilies

end
