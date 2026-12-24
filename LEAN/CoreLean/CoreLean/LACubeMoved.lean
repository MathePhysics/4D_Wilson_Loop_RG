module

public import CoreLean.LACubeChartT

@[expose] public section

/-! # The moved forms of the charts of corresponding cubes

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the form `𝔥 = 𝓗(𝔟_B)` of
`lem:support-moved-minimiser` of a chart with support `W` and inner domain `Ω`, at data `B` vanishing off the retained
bonds of `W`, is `φ(B − B_ext) + A_ext(B)` (`retainedSupportMovedForm`): the comparison solution at the interior data,
which are the data on the retained bonds of `Ω` (`sub_extData_eq`), and the exterior form, which reads `B` at the bonds
of scale `0` of `W` off `Ω`. Both are carried by the grid map, the first by `cube_comparison_transport` (the carried
interior data being the interior data of the carried function, `rowMap_zeroOff`, `rowMap_sub`), the second bond by
bond (`extForm_map`). So `𝔥'(B')(τx) = 𝔥(B)(x)` at the sites `x` of `X` (`movedForm_transport`).
* `zeroOff_pos`, `zeroOff_neg`, `rlb_mono`, `sub_extData_eq`, `rowMap_zeroOff`, `rowMap_sub`, `bondsOf_image_iff`,
  `extForm_map`, `movedForm_transport`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational RelativeAverage WalkLocal PairConcrete
  BlockFormDirichlet.LayerBump SequenceOperators

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WGrid

lemma zeroOff_pos (T : SeqDom) (W : Set (Site (SequenceAverages.N0 T))) (B : LBond T → Mat) {c : LBond T}
    (hc : c ∈ BlockFormDirichlet.retainedLayerBonds T (T.ef '' W)) : zeroOff T W B c = B c := by
  unfold zeroOff; rw [if_pos hc]

lemma zeroOff_neg (T : SeqDom) (W : Set (Site (SequenceAverages.N0 T))) (B : LBond T → Mat) {c : LBond T}
    (hc : c ∉ BlockFormDirichlet.retainedLayerBonds T (T.ef '' W)) : zeroOff T W B c = 0 := by
  unfold zeroOff; rw [if_neg hc]

/-- The retained bonds of a smaller set are retained bonds of the larger. -/
lemma rlb_mono (S : SeqDom) {Ω Ω' : Set (Tor (ellT S.L S.mT))} (h : Ω ⊆ Ω') :
    BlockFormDirichlet.retainedLayerBonds S Ω ⊆ BlockFormDirichlet.retainedLayerBonds S Ω' :=
  fun _ hc => ⟨h hc.1, h hc.2⟩

/-- **The interior data**: for data vanishing off the retained bonds of `W`, `B − B_ext` is the restriction of `B` to
the retained bonds of `Ω`. -/
lemma sub_extData_eq (T : SeqDom) (W : Set (Site (SequenceAverages.N0 T))) (Ω : Set (Tor (ellT T.L T.mT)))
    (B : LBond T → Mat) (hB : zeroOff T W B = B) :
    B - retainedSupportExteriorData (S := T) W Ω B = zeroOff T (T.ef ⁻¹' Ω) B := by
  funext c
  have hBc := congrFun hB c
  have hf := rlb_fine T Ω
  rw [Pi.sub_apply]
  unfold retainedSupportExteriorData
  by_cases h1 : c ∈ BlockFormDirichlet.retainedLayerBonds T Ω
  · rw [if_neg (fun h => ((Set.mem_diff c).1 h).2 h1), sub_zero, zeroOff_pos T _ B (hf ▸ h1)]
  · rw [zeroOff_neg T _ B (fun h => h1 (hf ▸ h))]
    by_cases h2 : c ∈ BlockFormDirichlet.retainedLayerBonds T (T.ef '' W)
    · rw [if_pos ((Set.mem_diff c).2 ⟨h2, h1⟩), sub_self]
    · rw [if_neg (fun h => h2 ((Set.mem_diff c).1 h).1), sub_zero, ← hBc, zeroOff_neg T W B h2]

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))
  {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)
  (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
  (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
  (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
  (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')

local notation "M" => minimalSeq G.T m₁ mc Z m hm hmc
local notation "M'" => minimalSeq G.T' m₁ mc Z' m hm' hmc'

/-- **The restriction of the carried function is the carried restriction**, for `V ⊆ W`. -/
lemma rowMap_zeroOff {V : Set (Site (SequenceAverages.N0 G.T))} (hVW : V ⊆ W) (B : LBond (M) → Mat) :
    zeroOff (M') (G.τ.map '' V) (G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' B) =
      G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' (zeroOff (M) V B) := by
  funext c'
  by_cases h : c' ∈ BlockFormDirichlet.retainedLayerBonds (M') ((M').ef '' (G.τ.map '' W))
  · obtain ⟨c, hc, hend, rfl, hcR⟩ := G.rlb_preimage hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' c' h
    rw [G.rowMap_apply hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' _ c hcR hc hend]
    by_cases hV : c ∈ BlockFormDirichlet.retainedLayerBonds (M) ((M).ef '' V)
    · rw [zeroOff_pos (M') _ _ (G.rlb_image hm hm' hmc hmc' Z Z' (hVW.trans hW) hΩ hΩX hmM hsm hsm' c hV hc hend),
        G.rowMap_apply hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' _ c hcR hc hend, zeroOff_pos (M) V B hV]
    · rw [zeroOff_neg (M') _ _ (G.rlb_image_not hm hm' hmc hmc' Z Z' (hVW.trans hW) hΩ hΩX hmM hsm hsm' c hV hc hend),
        zeroOff_neg (M) V B hV]
  · rw [G.rowMap_off hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' _ c' h]
    unfold zeroOff
    rw [G.rowMap_off hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' _ c' h]
    split_ifs <;> rfl

/-- **For data vanishing off the retained bonds of `V ⊆ W`, carrying by `V` and by `W` agree.** -/
lemma rowMap_sub {V : Set (Site (SequenceAverages.N0 G.T))} (hVW : V ⊆ W) (B₀ : LBond (M) → Mat)
    (hz : zeroOff (M) V B₀ = B₀) :
    G.rowMap hm hm' hmc hmc' Z Z' (hVW.trans hW) hΩ hΩX hmM hsm hsm' B₀ =
      G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' B₀ := by
  funext c'
  by_cases h : c' ∈ BlockFormDirichlet.retainedLayerBonds (M') ((M').ef '' (G.τ.map '' W))
  · obtain ⟨c, hc, hend, rfl, hcR⟩ := G.rlb_preimage hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' c' h
    rw [G.rowMap_apply hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' _ c hcR hc hend]
    by_cases hV : c ∈ BlockFormDirichlet.retainedLayerBonds (M) ((M).ef '' V)
    · exact G.rowMap_apply hm hm' hmc hmc' Z Z' (hVW.trans hW) hΩ hΩX hmM hsm hsm' _ c hV hc hend
    · rw [G.rowMap_off hm hm' hmc hmc' Z Z' (hVW.trans hW) hΩ hΩX hmM hsm hsm' _ _
        (G.rlb_image_not hm hm' hmc hmc' Z Z' (hVW.trans hW) hΩ hΩX hmM hsm hsm' c hV hc hend),
        ← hz, zeroOff_neg (M) V B₀ hV]
  · rw [G.rowMap_off hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' _ c' h]
    refine G.rowMap_off hm hm' hmc hmc' Z Z' (hVW.trans hW) hΩ hΩX hmM hsm hsm' _ c' fun hV' => h ?_
    obtain ⟨c, hc, hend, rfl, hcR⟩ := G.rlb_preimage hm hm' hmc hmc' Z Z' (hVW.trans hW) hΩ hΩX hmM hsm hsm' c' hV'
    exact G.rlb_image hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' c
      (rlb_mono (M) (Set.image_mono hVW) hcR) hc hend

include hW in
/-- **The bonds of `W` at a site of `X` correspond to those of `τ(W)` at its image.** -/
lemma bondsOf_image_iff {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (μ : Fin 4) :
    x ∈ bondsOf W μ ↔ G.τ.map x ∈ bondsOf (G.τ.map '' W) (G.τ.σ μ) := by
  refine ⟨G.bondsOf_map hW, fun h => ?_⟩
  obtain ⟨y, hy, he⟩ := G.bondsOf_pre hW h
  rwa [← G.τ.injOn (hW hy.1) hx he]

end WGrid

namespace WGrid

variable (G : WGrid) {Gg : GaugeGroup N} {hG : Gg.LieInput} [NeZero N] (P : DerivedConstants hG G.T.L) {mc m : ℕ}
  (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT) (hmc' : mc ≤ G.T'.mT)
  (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT))) (hm₁ : P.m₁ ≤ mc)
  (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' P.m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T P.m₁ mc Z i))
  (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T P.m₁ mc Z i ⊆ G.X)
  (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
  (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')

local notation "M" => minimalSeq G.T P.m₁ mc Z m hm hmc
local notation "M'" => minimalSeq G.T' P.m₁ mc Z' m hm' hmc'
local notation "A" => retainedBaseReblock (M) P.m₁ hm₁ (retained_base_cells hm₁)
local notation "A'" => retainedBaseReblock (M') P.m₁ hm₁ (retained_base_cells hm₁)

/-- **The exterior forms correspond**: at a site `x` of `X`, the exterior form of the carried function at `τx` is the
exterior form of `B` at `x`, `B` read at the bond of scale `0` of `x` and its image. -/
lemma extForm_map {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)
    (ΩD : Set (Tor (ellT G.T.L G.T.mT))) (ΩD' : Set (Tor (ellT G.T'.L G.T'.mT)))
    (hWX : G.T.ef ⁻¹' ΩD ⊆ G.X) (hW' : G.τ.map '' (G.T.ef ⁻¹' ΩD) = G.T'.ef ⁻¹' ΩD')
    (hΩ₁ : (A).IsWide ΩD) (hΩ₂ : (A').IsWide ΩD') (B : LBond (A) → Mat)
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (μ : Fin 4) :
    retainedSupportExteriorForm (S := A') (G.τ.map '' W) ΩD' hΩ₂
        (G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' B) (G.τ.σ μ) (G.τ.map x) =
      retainedSupportExteriorForm (S := A) W ΩD hΩ₁ B μ x := by
  have hiW := G.bondsOf_image_iff hW hx μ
  have hiΩ := G.bondsOf_image_iff hWX hx μ
  rw [hW'] at hiΩ
  unfold retainedSupportExteriorForm
  split_ifs with h' h h
  · -- the bond of scale `0` at `x` and its image
    refine (fun (p : (μ, x) ∉ supportInteriorBonds (A)) (p' : (G.τ.σ μ, G.τ.map x) ∉ supportInteriorBonds (A')) => ?_)
      (retained_nested_outside_scale_zero (S := A) ΩD (retained_landau_wide_domain_conditions (S := A) ΩD hΩ₁).1
        μ x h.2)
      (retained_nested_outside_scale_zero (S := A') ΩD' (retained_landau_wide_domain_conditions (S := A') ΩD' hΩ₂).1
        (G.τ.σ μ) _ h'.2)
    obtain ⟨c, hcdef⟩ : ∃ c, c = supportZeroBond (S := A) μ x p := ⟨_, rfl⟩
    rw [← hcdef]
    have hc1 : c.1 = ((0 : ℕ), (M).ef x, μ) := by rw [hcdef]; rfl
    have hinit : initialFine (M) c = x :=
      ef_inj ((BlockFormDirichlet.LayerBump.ef_initialFine (M) c).trans (by rw [hc1]))
    have e1 : ∀ y : Site (SequenceAverages.N0 G.T),
        y + CoreLean.unit (SequenceAverages.N0 G.T) μ = ofs y (Pi.single μ 1) := fun y => by
      have := ofs_add_single y 0 μ 1
      rwa [zero_add, GridMaps.ofs_zero, one_smul, eq_comm] at this
    have hc : initialFine (M) c ∈ G.X := by rw [hinit]; exact hx
    have hend : ofs (initialFine (M) c) (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ)) ∈ G.X := by
      have h2 : ofs x (Pi.single μ ((G.S.L ^ 0 : ℕ) : ℤ)) = x + CoreLean.unit (SequenceAverages.N0 G.T) μ := by
        rw [e1]; norm_num
      rw [hinit, hc1]
      show ofs x (Pi.single μ ((G.S.L ^ 0 : ℕ) : ℤ)) ∈ G.X
      rw [h2]
      exact hW h.1.2
    have hcR : c ∈ BlockFormDirichlet.retainedLayerBonds (M) ((M).ef '' W) := by
      rw [hcdef]
      refine ⟨⟨x, h.1.1, rfl⟩, ⟨x + CoreLean.unit (SequenceAverages.N0 G.T) μ, h.1.2, ?_⟩⟩
      exact SFBounds.ef_add_unit (S := A) x μ
    have hc' : supportZeroBond (S := A') (G.τ.σ μ) (G.τ.map x) p' =
        G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend := by
      apply Subtype.ext
      show ((0 : ℕ), (A').ef (G.τ.map x), G.τ.σ μ) = (c.1.1, G.T'.ef (G.τ.map (initialFine (M) c)), G.τ.σ c.1.2.2)
      rw [hinit, hc1]
      rfl
    rw [hc', show aC (A') = aC (A) from G.aC_eq]
    congr 1
    exact G.rowMap_apply hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' B c hcR hc hend
  · exact absurd ⟨hiW.2 h'.1, fun h₃ => h'.2 (hiΩ.1 h₃)⟩ h
  · exact absurd ⟨hiW.1 h.1, fun h₂ => h.2 (hiΩ.2 h₂)⟩ h'
  · rfl

/-- **The moved forms of the charts of corresponding cubes correspond** (see the module documentation): for data `B`
with values in `𝔤^c`, of norm less than the radii of both charts, and vanishing off the retained bonds of the support
`W`, `𝔥'(B')(τx) = 𝔥(B)(x)` at the sites `x` of `X`, `B'` the data carried by `τ` to the support `τ(W)`. -/
theorem movedForm_transportN (hGc : IsClosed Gg.mats) (n' : ℕ) (hvd : G.τ.isId = false → ∀ μ, ((G.T.L ^ (P.m₁ + n' + 1) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hmn' : m ≤ P.m₁ + n' + 1)
    (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (hZZ : G.T'.ef ⁻¹' Z' = G.τ.map '' (G.T.ef ⁻¹' Z))
    (ΩD : Set (Tor (ellT G.T.L G.T.mT))) (ΩD' : Set (Tor (ellT G.T'.L G.T'.mT)))
    (hRM : 2 * (A).L ≤ (A).R * (A).L ^ (A).mM) (hWide : (A).IsWide ΩD) (hΩ₂ : (A').IsWide ΩD')
    (hWX : G.T.ef ⁻¹' ΩD ⊆ G.X) (hW' : G.τ.map '' (G.T.ef ⁻¹' ΩD) = G.T'.ef ⁻¹' ΩD')
    (R : ℕ) (hR1 : 1 ≤ R)
    (hbox : ∀ y, G.T.ef y ∈ ΩD → ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs y w ∈ G.X)
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (hRR : ∀ j ≤ m, 2 * (Blocks.half G.T.L j : ℤ) + (radW (SequenceAverages.hS G.T) j : ℤ) + 1 ≤ (R : ℤ))
    (hRrad : ∀ j ≤ m, (radL (SequenceAverages.hS G.T) j 0 : ℤ) ≤ (R : ℤ))
    (hRb : ∀ j ≤ m, (G.S.L : ℤ) ^ (j - 1) * (((4 * SequenceAverages.hS (M) + 1 : ℕ) : ℤ) + 1) +
      ((G.S.L ^ j : ℕ) : ℤ) ≤ (R : ℤ))
    (hRs : ∀ c : LBond (M),
      2 * (G.S.L ^ (c.1.1 - 1) * (4 * SequenceAverages.hS (M) + 1 + 1)) < SequenceAverages.N0 G.T)
    (hRs' : ∀ c : LBond (M),
      2 * (G.S.L ^ (c.1.1 - 1) * (4 * SequenceAverages.hS (M) + 1 + 1)) < SequenceAverages.N0 G.T')
    (hNbig : ∀ c : LBond (M), ∀ j < c.1.1, 2 * ((7 * SequenceAverages.hS (M) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (M)) (M).mT (M).k j : ℤ))
    (hNbig' : ∀ c : LBond (M), ∀ j < c.1.1, 2 * ((7 * SequenceAverages.hS (M) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (M')) (M').mT (M').k j : ℤ))
    (V₀ : LBond (A) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (V₀' : LBond (A') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hV₀ : ∀ c hc hend, V₀' (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) = V₀ c)
    (hgd : G.τ.σ = 1 ∨ DataGood (M) V₀ ∧ ∀ l, 4 * SequenceAverages.hS (M) + 4 ≤
      MultiscaleAverages.nn (SequenceAverages.hS (M)) (M).mT (M).k l)
    (D₁ : Form1 N (SequenceAverages.N0 (A)) → BlockFormDirichlet.retainedLayerBonds (A) ΩD → Mat)
    (F₁ : lieForms (n := SequenceAverages.N0 (A)) hG → Form1 N (SequenceAverages.N0 (A)))
    (D₂ : Form1 N (SequenceAverages.N0 (A')) → BlockFormDirichlet.retainedLayerBonds (A') ΩD' → Mat)
    (F₂ : lieForms (n := SequenceAverages.N0 (A')) hG → Form1 N (SequenceAverages.N0 (A')))
    {r₁ δ βb B₆ B₆' r₂ δ' βb' B₆₂ B₆₂' : ℝ}
    (hInner₁ : RetainedSupportedInnerBackgroundAt (S := A) hG ΩD oneC V₀ D₁ F₁ r₁ δ βb B₆ B₆')
    (hInner₂ : RetainedSupportedInnerBackgroundAt (S := A') hG ΩD' oneC V₀' D₂ F₂ r₂ δ' βb' B₆₂ B₆₂')
    (hCov₁ : RetainedSupportInnerCovariance hG (A) ΩD oneC V₀ D₁ F₁ r₁)
    (hCov₂ : RetainedSupportInnerCovariance hG (A') ΩD' oneC V₀' D₂ F₂ r₂)
    {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X) (hΩW : G.T.ef ⁻¹' ΩD ⊆ W)
    (B : LBond (A) → Mat) (hB : ‖B‖ < min r₁ r₂) (hBl : ∀ c, B c ∈ Gg.lieC) (hBz : zeroOff (M) W B = B)
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (μ : Fin 4) :
    retainedSupportMovedForm (S := A') hG (G.τ.map '' W) ΩD' hΩ₂ oneC V₀' D₂ F₂
        (G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' B) (G.τ.σ μ) (G.τ.map x) =
      retainedSupportMovedForm (S := A) hG W ΩD hWide oneC V₀ D₁ F₁ B μ x := by
  have hext := G.extForm_map P hm hm' hmc hmc' Z Z' hm₁ hΩ hΩX hmM hsm hsm' hW ΩD ΩD' hWX hW' hWide hΩ₂ B hx μ
  -- the interior data on both sides
  have e1 : B - retainedSupportExteriorData (S := A) W ΩD B = zeroOff (M) (G.T.ef ⁻¹' ΩD) B :=
    sub_extData_eq (A) W ΩD B hBz
  have hB' : zeroOff (M') (G.τ.map '' W) (G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' B) =
      G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' B :=
    (G.rowMap_zeroOff hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' subset_rfl B).trans (by rw [hBz])
  have e2 := sub_extData_eq (A') (G.τ.map '' W) ΩD' (G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' B) hB'
  have e3 : zeroOff (A') ((A').ef ⁻¹' ΩD') (G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' B) =
      G.rowMap hm hm' hmc hmc' Z Z' hWX hΩ hΩX hmM hsm hsm' (zeroOff (M) (G.T.ef ⁻¹' ΩD) B) := by
    rw [show (A').ef ⁻¹' ΩD' = G.τ.map '' (G.T.ef ⁻¹' ΩD) from hW'.symm]
    exact (G.rowMap_zeroOff hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' hΩW B).trans
      (G.rowMap_sub hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' hΩW _
        (zeroOff_zeroOff (M) (G.T.ef ⁻¹' ΩD) B)).symm
  -- the interior data and their size
  have hn₀ : ‖zeroOff (M) (G.T.ef ⁻¹' ΩD) B‖ < min r₁ r₂ := (norm_zeroOff_le _ _ B).trans_lt hB
  have hl₀ : ∀ c, zeroOff (M) (G.T.ef ⁻¹' ΩD) B c ∈ Gg.lieC := zeroOff_mem _ _ (CoreLean.RetainedSmallField.SignedPerm.lieC_zero hG) hBl
  have hcomp := G.cube_comparison_transportN P hm hm' hmc hmc' Z Z' hm₁ hGc hΩ hΩX hmM n' hvd hmn' hsm hsm' hZX hZZ ΩD ΩD'
    hRM hWide hWX hW' R hR1 hbox hRN hRN' hRR hRrad hRb hRs hRs' hNbig hNbig' V₀ V₀' hV₀ hgd D₁ F₁ D₂ F₂ hInner₁
    hInner₂ hCov₁ hCov₂ _ hn₀ hl₀ (zeroOff_zeroOff (M) (G.T.ef ⁻¹' ΩD) B)
  -- the comparison solution at the interior data vanishes off the inner domain
  have hP := (hInner₁.2 (zeroOff (M) (G.T.ef ⁻¹' ΩD) B) hl₀ (hn₀.le.trans (min_le_left _ _))).2.1
  have hvan : ∀ μ z, z ∉ G.T.ef ⁻¹' ΩD →
      retainedSupportedComparisonSolution (S := A) hG ΩD oneC V₀ D₁ F₁ (zeroOff (M) (G.T.ef ⁻¹' ΩD) B) μ z = 0 :=
    fun μ z hz => by
      rw [← hP]
      exact piF1_apply_nmem hG (fun h => hz h.1)
  unfold retainedSupportMovedForm
  rw [e2, e1, e3, ← hcomp]
  have ht := G.transportF1L_map_supp _ hvan hx μ
  refine (congrArg₂ (· + ·) ht hext :)


/-- The statement with `m₁ ≤ m_M + n` in place of the divisibility of the vector of `τ` (`minGrid_hvd`). -/
theorem movedForm_transport (hGc : IsClosed Gg.mats) (hm₁n : P.m₁ ≤ G.T.mM + G.n)
    (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (hZZ : G.T'.ef ⁻¹' Z' = G.τ.map '' (G.T.ef ⁻¹' Z))
    (ΩD : Set (Tor (ellT G.T.L G.T.mT))) (ΩD' : Set (Tor (ellT G.T'.L G.T'.mT)))
    (hRM : 2 * (A).L ≤ (A).R * (A).L ^ (A).mM) (hWide : (A).IsWide ΩD) (hΩ₂ : (A').IsWide ΩD')
    (hWX : G.T.ef ⁻¹' ΩD ⊆ G.X) (hW' : G.τ.map '' (G.T.ef ⁻¹' ΩD) = G.T'.ef ⁻¹' ΩD')
    (R : ℕ) (hR1 : 1 ≤ R)
    (hbox : ∀ y, G.T.ef y ∈ ΩD → ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs y w ∈ G.X)
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (hRR : ∀ j ≤ m, 2 * (Blocks.half G.T.L j : ℤ) + (radW (SequenceAverages.hS G.T) j : ℤ) + 1 ≤ (R : ℤ))
    (hRrad : ∀ j ≤ m, (radL (SequenceAverages.hS G.T) j 0 : ℤ) ≤ (R : ℤ))
    (hRb : ∀ j ≤ m, (G.S.L : ℤ) ^ (j - 1) * (((4 * SequenceAverages.hS (M) + 1 : ℕ) : ℤ) + 1) +
      ((G.S.L ^ j : ℕ) : ℤ) ≤ (R : ℤ))
    (hRs : ∀ c : LBond (M),
      2 * (G.S.L ^ (c.1.1 - 1) * (4 * SequenceAverages.hS (M) + 1 + 1)) < SequenceAverages.N0 G.T)
    (hRs' : ∀ c : LBond (M),
      2 * (G.S.L ^ (c.1.1 - 1) * (4 * SequenceAverages.hS (M) + 1 + 1)) < SequenceAverages.N0 G.T')
    (hNbig : ∀ c : LBond (M), ∀ j < c.1.1, 2 * ((7 * SequenceAverages.hS (M) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (M)) (M).mT (M).k j : ℤ))
    (hNbig' : ∀ c : LBond (M), ∀ j < c.1.1, 2 * ((7 * SequenceAverages.hS (M) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (M')) (M').mT (M').k j : ℤ))
    (V₀ : LBond (A) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (V₀' : LBond (A') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hV₀ : ∀ c hc hend, V₀' (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) = V₀ c)
    (hgd : G.τ.σ = 1 ∨ DataGood (M) V₀ ∧ ∀ l, 4 * SequenceAverages.hS (M) + 4 ≤
      MultiscaleAverages.nn (SequenceAverages.hS (M)) (M).mT (M).k l)
    (D₁ : Form1 N (SequenceAverages.N0 (A)) → BlockFormDirichlet.retainedLayerBonds (A) ΩD → Mat)
    (F₁ : lieForms (n := SequenceAverages.N0 (A)) hG → Form1 N (SequenceAverages.N0 (A)))
    (D₂ : Form1 N (SequenceAverages.N0 (A')) → BlockFormDirichlet.retainedLayerBonds (A') ΩD' → Mat)
    (F₂ : lieForms (n := SequenceAverages.N0 (A')) hG → Form1 N (SequenceAverages.N0 (A')))
    {r₁ δ βb B₆ B₆' r₂ δ' βb' B₆₂ B₆₂' : ℝ}
    (hInner₁ : RetainedSupportedInnerBackgroundAt (S := A) hG ΩD oneC V₀ D₁ F₁ r₁ δ βb B₆ B₆')
    (hInner₂ : RetainedSupportedInnerBackgroundAt (S := A') hG ΩD' oneC V₀' D₂ F₂ r₂ δ' βb' B₆₂ B₆₂')
    (hCov₁ : RetainedSupportInnerCovariance hG (A) ΩD oneC V₀ D₁ F₁ r₁)
    (hCov₂ : RetainedSupportInnerCovariance hG (A') ΩD' oneC V₀' D₂ F₂ r₂)
    {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X) (hΩW : G.T.ef ⁻¹' ΩD ⊆ W)
    (B : LBond (A) → Mat) (hB : ‖B‖ < min r₁ r₂) (hBl : ∀ c, B c ∈ Gg.lieC) (hBz : zeroOff (M) W B = B)
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (μ : Fin 4) :
    retainedSupportMovedForm (S := A') hG (G.τ.map '' W) ΩD' hΩ₂ oneC V₀' D₂ F₂
        (G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' B) (G.τ.σ μ) (G.τ.map x) =
      retainedSupportMovedForm (S := A) hG W ΩD hWide oneC V₀ D₁ F₁ B μ x :=
  G.movedForm_transportN P hm hm' hmc hmc' Z Z' hm₁ hΩ hΩX hmM hsm hsm' hGc _ (G.minGrid_hvd hm₁n) (by omega)
    hZX hZZ ΩD ΩD' hRM hWide hΩ₂ hWX hW' R hR1 hbox hRN hRN' hRR hRrad hRb hRs hRs' hNbig hNbig' V₀ V₀' hV₀
    hgd D₁ F₁ D₂ F₂ hInner₁ hInner₂ hCov₁ hCov₂ hW hΩW B hB hBl hBz hx μ

end WGrid
end GridMaps
end CoreLean

end
