module

public import CoreLean.LABgPot
public import CoreLean.WilsonLoop.Core.CauchyPotentials
public import CoreLean.WilsonLoop.Core.ParamFieldRead
public import CoreLean.WilsonLoop.Core.StepGrid

/-!
# The field with parameters of the cubes of the step

For the objects of a step, a quadruple `q`, and a function `A` on the bonds: the form `𝓗°(s)` with the centre a set `X`
of cubes of `π_n` and the parameters of the cubes of a set `Z`, both given by the indices of the cubes
(`prop:cauchy-potentials`, Core, `BALABAN_CORE.tex`).

* `rangedFieldOf`: the form as a function of data without a background; `rangedField`: the form at the objects of a step; `FieldData`: the hypotheses on the quadruple and on the data on the cubes of `X ∪ Z`.
* `rangedField_restrict`: at parameters which vanish outside `W ⊂ Z` it is the form with the parameters of `W`.
* `rangedField_eq_zero`: it vanishes outside the cubes of `X ∪ Z`.
* `rangedField_congr`: at the sites of the cubes of `R ⊂ X ∪ Z` it depends on the parameters of the cubes linked to `R`
  in `X ∪ Z` only.
* `analyticAt_rangedField`: it is holomorphic in the parameters.
-/

@[expose] public section

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC
set_option hygiene false in
local notation "wH" => trip3W (tωP O.hD F.RW F.hRW) (walkZ O.hD F.RW) (tωM O.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "fH" => tKH F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "w0" => trip3W (tωG O.hD F.hRW) (walkZ O.hD F.RW) (tωY O.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "f0" => tKH0 F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "wT" => tωGt O.hD F.hRW F.hRXW
set_option hygiene false in
local notation "fT" => tKGt F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb

/-- The centres of the cubes of `X`, as points of the torus of the sequence of the walks. -/
def wcells (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (X : Finset (scaleGrid S n).Idx) : Finset (Tor (ellT (TT).L (TT).mT)) := gcells S n X

set_option hygiene false in
local notation "gT" => wcells S n mw hmw' hC

/-- **The form `𝓗°(s)` as a function of data without a background**: the walks and the sets of bonds of the coordinates. -/
def rangedFieldOf (hG : G.LieInput) (rM : ℝ) (F : WalkNums) (a₃ a₅ : ℝ) {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R} (heM : F.e + 1 ≤ (TT).mM)
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] (hD : GridDirichlet (TT) hM hR ΩD) (cs : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n))
    (bs : Finset (Fin 4 × FineL (hS S) S.mT S.k n)) (q : Quad (TT) N) (g : ℝ)
    (A : Form1 N (nn (hS S) S.mT S.k n)) (X Z : Finset (scaleGrid S n).Idx) (p : (scaleGrid S n).Idx → ℂ) :
    Form1 N (SequenceAverages.N0 S) :=
  centreField S n mw hmw' hC hD (trip3W (tωP hD F.RW F.hRW) (walkZ hD F.RW) (tωM hD F.hRW F.hRXW))
    (tKH F.hme heM hD G hG F.hRW F.hRXW F.γb) (trip3W (tωG hD F.hRW) (walkZ hD F.RW) (tωY hD F.hRW F.hRXW)) (tKH0 F.hme heM hD G hG F.hRW F.hRXW F.γb)
    (tωGt hD F.hRW F.hRXW) (tKGt F.hme heM hD G hG F.hRW F.hRXW F.γb) a₃ a₅ hG cs bs rM g q (gT X) (gT Z)
    (fun c => p (Function.invFun (gctr S n) c.1)) A

/-- **The form `𝓗°(s)`** with the centre the cubes of `X` and the parameters `s` of the cubes of `Z`. -/
def rangedField {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) (q : Quad (TT) N) (g : ℝ)
    (A : Form1 N (nn (hS S) S.mT S.k n)) (X Z : Finset (scaleGrid S n).Idx) (p : (scaleGrid S n).Idx → ℂ) :
    Form1 N (SequenceAverages.N0 S) :=
  rangedFieldOf hG rM F a₃ a₅ O.heM O.hD O.σ.cset O.σ.bset q g A X Z p

/-- **The hypotheses on the quadruple `(e^{iηa}U', K, ψ, p)` and on `A`** on the cubes of `X ∪ Z`: the quadruple is
admissible there, and the data `𝔟(q; A)` are small on the cubes of `X` and of the subsets of `Z`. -/
structure FieldData {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
    (U' : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))) (g : ℝ)
    (A : Form1 N (nn (hS S) S.mT S.k n)) (X Z : Finset (scaleGrid S n).Idx) : Prop where
  lie : LieCQuad G v
  skew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x
  adm : WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β)
    ((TT).ef ⁻¹' gset S n (X ∪ Z)) (Quad.move U' v)
  small : ∀ W ⊆ Z, Real.exp (112 * κp) * retainedTripleSetLayerNorm
    (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT W))
      (fun _ => 1) (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X))
        (gT W)) (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U' v) A)) ≤
          c₁₂
  disj : Disjoint Z X

section Lemmata

variable {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {U' : Config N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))}
  {v : Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
    Form2 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
      Form0 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))} {g : ℝ}
  {A : Form1 N (nn (hS S) S.mT S.k n)} {X Z W : Finset (scaleGrid S n).Idx} {p p' : (scaleGrid S n).Idx → ℂ}

theorem invFun_gctr (hn : n ≤ S.k) (c : (scaleGrid S n).Idx) : Function.invFun (gctr S n) (gctr S n c) = c :=
  Function.leftInverse_invFun (gctr_injective hn) c

theorem YSigma_gcells (X Z : Finset (scaleGrid S n).Idx) :
    YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z) =
      (TT).ef ⁻¹' gset S n (X ∪ Z) := by
  rw [gset_eq_gcells, gcells_union, Finset.set_biUnion_union]
  rfl

theorem FieldData.mono (h : FieldData O U' v g A X Z) (hWZ : W ⊆ Z) : FieldData O U' v g A X W where
  lie := h.lie
  skew := h.skew
  adm := h.adm.mono (Set.preimage_mono (gset_mono (Finset.union_subset_union_right hWZ)))
  small W' hW' := h.small W' (hW'.trans hWZ)
  disj := h.disj.mono_left hWZ

theorem FieldData.nonneg (h : FieldData O U' v g A X Z) : 0 ≤ c₁₂ :=
  (mul_nonneg (Real.exp_pos _).le (retainedTripleSetLayerNorm_nonneg _ _ (fun _ => zero_le_one) _)).trans
    (h.small ∅ (Finset.empty_subset _))

/-- The cubes of `Z` are cubes of parameters of the centre `X`. -/
theorem FieldData.gcells_subset (h : FieldData O U' v g A X Z) :
    ((gT Z) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      WalkFamilies.paramCubes (S := TT) S.mM n (centreYc S n mw hmw' hC (gT X)) := fun c hc => by
  have hL := gcells_subset_lat hj.le Z hc
  refine ⟨hL, fun hsub => ?_⟩
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc)
  have h1 : gset S n {k} ⊆ gset S n X := by
    rw [gset_eq_gcells, gset_eq_gcells]
    refine Set.iUnion₂_subset fun c hc => ?_
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hc
    rw [Finset.mem_singleton.1 hk']
    exact hsub
  exact Finset.disjoint_left.1 h.disj hk (Finset.singleton_subset_iff.1 ((gset_subset_iff hj.le).1 h1))

/-- The data at the subsets of the set of the centres of the cubes of `Z`. -/
theorem FieldData.small' (h : FieldData O U' v g A X Z) {τ : Finset (Tor (ellT (TT).L (TT).mT))} (hτ : τ ⊆ gT Z) :
    Real.exp (112 * κp) * retainedTripleSetLayerNorm
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) τ) (fun _ => 1)
        (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) τ)
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U' v) A)) ≤ c₁₂ := by
  have e : gT (Z.filter fun k => gctr S n k ∈ τ) = τ := by
    ext c
    constructor
    · intro hc
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hc
      exact (Finset.mem_filter.1 hk).2
    · intro hc
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (hτ hc)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hk, hc⟩)
  have h1 := h.small _ (Finset.filter_subset (fun k => gctr S n k ∈ τ) Z)
  rwa [e] at h1

/-- The zero data are small. -/
theorem FieldData.small_zero (h : FieldData O U' v g A X Z) (τ : Finset (Tor (ellT (TT).L (TT).mT))) :
    Real.exp (112 * κp) * retainedTripleSetLayerNorm
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) τ) (fun _ => 1)
        (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) τ) (0 : LBond (TT) → Mat)) ≤ c₁₂ := by
  refine (mul_le_mul_of_nonneg_left ((retainedTripleSetLayerNorm_le _ _ _ le_rfl).2 fun c => ?_)
    (Real.exp_pos _).le).trans ((mul_zero _).trans_le h.nonneg)
  show _ * ‖(0 : LBond (TT) → Mat) c.val‖ ≤ 0
  rw [Pi.zero_apply, norm_zero, mul_zero]

theorem rowsQ_mem (q : Quad (TT) N) (c : LBond (TT)) :
    rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g q A c ∈ G.lieC := rowsProj_mem hG _ _

omit [NeZero N] in
theorem zero_mem_lieC (hG : G.LieInput) (c : LBond (TT)) : (0 : LBond (TT) → Mat) c ∈ G.lieC :=
  (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _)

/-- The form reads the parameters of the cubes of `Z` only. -/
theorem rangedField_params (q : Quad (TT) N) (hpp : ∀ c ∈ Z, p c = p' c) :
    rangedField O q g A X Z p = rangedField O q g A X Z p' := by
  unfold rangedField rangedFieldOf
  refine congrArg (fun s => centreField S n mw hmw' hC O.hD wH fH w0 f0 wT fT a₃ a₅ hG O.σ.cset O.σ.bset rM g q (gT X)
    (gT Z) s A) (funext fun ⟨c, hc⟩ => ?_)
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hc
  show p (Function.invFun (gctr S n) (gctr S n k)) = p' (Function.invFun (gctr S n) (gctr S n k))
  rw [invFun_gctr hj.le]
  exact hpp k hk

/-- **The form at parameters which vanish outside `W ⊂ Z` is the form with the parameters of `W`.** -/
theorem rangedField_restrict (h : FieldData O U' v g A X Z) (hWZ : W ⊆ Z) (hp : ∀ c, ‖p c‖ < Real.exp κp)
    (hp0 : ∀ c ∈ Z, c ∉ W → p c = 0) :
    rangedField O (Quad.move U' v) g A X Z p = rangedField O (Quad.move U' v) g A X W p := by
  set ρ : Finset (gT Z) := Finset.univ.filter fun c => Function.invFun (gctr S n) c.1 ∈ W with hρ
  have hfin : finT ρ = gT W := by
    ext c
    simp only [finT, Finset.mem_map, hρ, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨⟨_, hc⟩, hcW, rfl⟩
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hc
      rw [invFun_gctr hj.le] at hcW
      exact Finset.mem_image_of_mem _ hcW
    · intro hc
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hc
      exact ⟨⟨_, Finset.mem_image_of_mem _ (hWZ hk)⟩, by rwa [invFun_gctr hj.le], rfl⟩
  have hoff : ∀ c ∉ ρ, p (Function.invFun (gctr S n) c.1) = 0 := fun ⟨c, hc⟩ hcρ => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hc
    rw [invFun_gctr hj.le]
    refine hp0 k hk fun hkW => hcρ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    show Function.invFun (gctr S n) (gctr S n k) ∈ W
    rwa [invFun_gctr hj.le]
  have hadm := h.adm
  rw [← YSigma_gcells X Z] at hadm
  have key : ∀ (𝔟 : LBond (TT) → Mat), (∀ c, 𝔟 c ∈ G.lieC) →
      (∀ σ : Finset (Tor (ellT (TT).L (TT).mT)), σ ⊆ gT Z → Real.exp (112 * κp) * retainedTripleSetLayerNorm
        (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) σ) (fun _ => 1)
          (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) σ) 𝔟) ≤ c₁₂) →
      ∀ τ : Finset (Tor (ellT (TT).L (TT).mT)), finT ρ = τ →
      (paramField hG S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z) wH fH w0 f0
        wT fT a₃ a₅ (extendParam (S := TT) (gT Z) fun c => p (Function.invFun (gctr S n) c.1)) (Quad.move U' v)
          (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)) 𝔟)).val =
      (paramField hG S.mM n (centreYc S n mw hmw' hC (gT X)) τ wH fH w0 f0
        wT fT a₃ a₅ (extendParam (S := TT) τ fun c => p (Function.invFun (gctr S n) c.1)) (Quad.move U' v)
          (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) τ) 𝔟)).val := by
    rintro 𝔟 h𝔟 h𝔟s _ rfl
    exact O.mono _ (gT Z) h.gcells_subset U' v h.lie h.skew hadm 𝔟 h𝔟 h𝔟s ρ _ (fun c => hp _) hoff
  exact congrArg₂ (· - ·) (key _ (rowsQ_mem _) (fun σ hσ => h.small' hσ) _ hfin)
    (key 0 (zero_mem_lieC hG) (fun σ _ => h.small_zero σ) _ hfin)

/-- **The form vanishes outside the cubes of `X ∪ Z`.** -/
theorem rangedField_eq_zero (h : FieldData O U' v g A X Z) (hp : ∀ c, ‖p c‖ < Real.exp κp)
    {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∉ gset S n (X ∪ Z)) (μ : Fin 4) :
    rangedField O (Quad.move U' v) g A X Z p μ x = 0 := by
  have hadm := h.adm
  rw [← YSigma_gcells X Z] at hadm
  have hfin : finT (Finset.univ : Finset (gT Z)) = gT Z := by
    unfold finT; rw [← Finset.attach_eq_univ, Finset.attach_map_val]
  have hx' : x ∉ YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (gT X))
      (finT (Finset.univ : Finset (gT Z)) : Finset (Tor (ellT (TT).L (TT).mT))) := by
    rw [hfin, YSigma_gcells]; exact hx
  have h1 := paramField_eq_zero_off hG (O.pf _) (O.mono _) (gT Z) h.gcells_subset U' v h.lie h.skew hadm _
    (rowsQ_mem (g := g) (A := A) (Quad.move U' v)) (fun σ hσ => h.small' hσ) Finset.univ (fun c => p (Function.invFun (gctr S n) c.1)) (fun c => hp _)
    (fun c hc => absurd (Finset.mem_univ c) hc) hx' μ
  have h2 := paramField_eq_zero_off hG (O.pf _) (O.mono _) (gT Z) h.gcells_subset U' v h.lie h.skew hadm _
    (zero_mem_lieC hG) (fun σ _ => h.small_zero σ) Finset.univ (fun c => p (Function.invFun (gctr S n) c.1)) (fun c => hp _)
    (fun c hc => absurd (Finset.mem_univ c) hc) hx' μ
  exact (congrArg₂ (· - ·) h1 h2).trans (sub_zero 0)

/-- **At the sites of the cubes of `R ⊂ X ∪ Z` the form depends on the parameters of the cubes linked to `R` in
`X ∪ Z` only.** -/
theorem rangedField_congr (h : FieldData O U' v g A X Z) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (hp : ∀ c, ‖p c‖ < Real.exp κp) (hp' : ∀ c, ‖p' c‖ < Real.exp κp) {R : Finset (scaleGrid S n).Idx}
    (hRX : R ⊆ X ∪ Z) (hpp : ∀ c ∈ Z, (∃ r ∈ R, Cubes.Linked (X ∪ Z) r c) → p c = p' c)
    {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ gset S n R) (μ : Fin 4) :
    rangedField O (Quad.move U' v) g A X Z p μ x = rangedField O (Quad.move U' v) g A X Z p' μ x := by
  have hadm := h.adm
  rw [← YSigma_gcells X Z] at hadm
  have hfin : finT (Finset.univ : Finset (gT Z)) = gT Z := by
    unfold finT; rw [← Finset.attach_eq_univ, Finset.attach_map_val]
  have hU : ((gT X) : Set (Tor (ellT (TT).L (TT).mT))) ∪
      (finT (Finset.univ : Finset (gT Z)) : Finset (Tor (ellT (TT).L (TT).mT))) = gT (X ∪ Z) := by
    rw [hfin, ← Finset.coe_union]
    exact congrArg _ (gcells_union X Z).symm
  have hR' : ((gT R) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      ((gT X) : Set (Tor (ellT (TT).L (TT).mT))) ∪
        (finT (Finset.univ : Finset (gT Z)) : Finset (Tor (ellT (TT).L (TT).mT))) := by
    rw [hU]; exact Finset.coe_subset.2 (gcells_mono hRX)
  -- the site lies in a cell joined to `R`
  have hxY : S.ef x ∈ Y0Set (S := TT) S.mM n (gT R)
      (((gT X) : Set (Tor (ellT (TT).L (TT).mT))) ∪
        (finT (Finset.univ : Finset (gT Z)) : Finset (Tor (ellT (TT).L (TT).mT)))) := by
    rw [gset_eq_gcells] at hx
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
    exact Set.mem_iUnion₂.2 ⟨c, ⟨c, Finset.mem_coe.2 hc, Relation.ReflTransGen.refl⟩, hxc⟩
  have key : ∀ (𝔟 : LBond (TT) → Mat), (∀ c, 𝔟 c ∈ G.lieC) →
      (∀ σ : Finset (Tor (ellT (TT).L (TT).mT)), σ ⊆ gT Z → Real.exp (112 * κp) * retainedTripleSetLayerNorm
        (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) σ) (fun _ => 1)
          (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) σ) 𝔟) ≤ c₁₂) →
      (paramField hG S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z) wH fH w0 f0
        wT fT a₃ a₅ (extendParam (S := TT) (gT Z) fun c => p (Function.invFun (gctr S n) c.1)) (Quad.move U' v)
          (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z))
            𝔟)).val μ x =
      (paramField hG S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z) wH fH w0 f0
        wT fT a₃ a₅ (extendParam (S := TT) (gT Z) fun c => p' (Function.invFun (gctr S n) c.1)) (Quad.move U' v)
          (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z))
            𝔟)).val μ x := fun 𝔟 h𝔟 h𝔟s => by
    have h1 := paramField_congr_reach hG (O.pf _) (O.mono _) (gT Z) h.gcells_subset U' v h.lie h.skew hadm 𝔟 h𝔟
      h𝔟s hmn (gcells_subset_lat hj.le X) rfl Finset.univ hR' (fun c => p' (Function.invFun (gctr S n) c.1))
      (fun c => p (Function.invFun (gctr S n) c.1)) (fun c => hp' _) (fun c => hp _)
      (fun c hc => absurd (Finset.mem_univ c) hc) (fun c hc => absurd (Finset.mem_univ c) hc) fun ⟨c, hc⟩ _ hcr => by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hc
        show p' (Function.invFun (gctr S n) (gctr S n k)) = p (Function.invFun (gctr S n) (gctr S n k))
        rw [invFun_gctr hj.le]
        exact (hpp k hk (linked_of_mem_reachCells hj.le rfl
          ((Set.union_eq_self_of_subset_left hR').trans hU) hcr)).symm
    have h2 := congrFun (congrFun h1 μ) x
    exact (ite_eq_left hxY).symm.trans (h2.trans (ite_eq_left hxY))
  exact congrArg₂ (· - ·) (key _ (rowsQ_mem _) fun σ hσ => h.small' hσ) (key 0 (zero_mem_lieC hG) fun σ _ => h.small_zero σ)

/-- **The form is holomorphic in the parameters**, along a holomorphic family of them. -/
theorem analyticAt_rangedField (h : FieldData O U' v g A X Z) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : E → (scaleGrid S n).Idx → ℂ} {e : E} (hP : ∀ c, AnalyticAt ℂ (fun e => P e c) e)
    (hp : ∀ c, ‖P e c‖ < Real.exp κp) :
    AnalyticAt ℂ (fun e => rangedField O (Quad.move U' v) g A X Z (P e)) e := by
  have hadm := h.adm
  rw [← YSigma_gcells X Z] at hadm
  have huniv : ∀ H : Form1 N (SequenceAverages.N0 S), formP (S := TT) Set.univ H = H := fun H => by
    funext μ x; exact ite_eq_left (Set.mem_univ _)
  have hin : AnalyticAt ℂ (fun e => fun c : gT Z => P e (Function.invFun (gctr S n) c.1)) e :=
    analyticAt_pi_iff.2 fun c => hP _
  have key : ∀ (𝔟 : LBond (TT) → Mat), (∀ c, 𝔟 c ∈ G.lieC) →
      Real.exp (112 * κp) * retainedTripleSetLayerNorm
        (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)) (fun _ => 1)
          (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)) 𝔟) ≤
            c₁₂ →
      AnalyticAt ℂ (fun e => (paramField hG S.mM n (centreYc S n mw hmw' hC (gT X))
        (gT Z) wH fH w0 f0 wT fT a₃ a₅
          (extendParam (S := TT) (gT Z) fun c => P e (Function.invFun (gctr S n) c.1)) (Quad.move U' v)
          (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z))
            𝔟)).val) e := fun 𝔟 h𝔟 h𝔟s => by
    have h1 := field_analyticAt hG (O.pf _) (gT Z) h.gcells_subset U' v h.lie h.skew hadm 𝔟 h𝔟 h𝔟s Set.univ
      (fun c => P e (Function.invFun (gctr S n) c.1)) fun c => hp _
    have h2 := AnalyticAt.comp_of_eq h1 hin rfl
    refine h2.congr (Filter.Eventually.of_forall fun e' => ?_)
    exact huniv _
  exact (key _ (rowsQ_mem _) (h.small' subset_rfl)).sub (key 0 (zero_mem_lieC hG) (h.small_zero _))

end Lemmata

end CoreLean.WilsonLoop

end
