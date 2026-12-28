module

public import CoreLean.GD14

@[expose] public section

/-! # `lem:g-walks`: `D_κ gwTerms 𝒢_□` as the sum of the products (G4)–(G12)

BALABAN_CORE.tex, proof of `lem:g-walks` (l. 9966–9984). On functions vanishing off `𝐁` the indicators `χ`, `1 - χ`,
`χ_□`, `1 - χ_□` are the restrictions to the blocks of the points of `Y^in(□)`, `Y^out(□)`, `{χ_□ ≠ 0}`, `{χ_□ = 0}`
(`inC_rest`, `inC_compl_rest`, `chiq_rest`, `chiq_compl_rest`); the values of `Q'` and of `C` vanish off `𝐁`
(`Qd_vanish`, `blockSiteInverse_off`). `𝒜_□` ends with `χ` (`gwA_chi`), and `𝒢_□J` is supported in the blocks of
`Y^h(□)` (`gwG_YhG`). With the identity `gwTerms_D` this writes `D_κ gwTerms 𝒢_□` as the sum of the composed
operators of the families (G4)–(G12), in the form of the product lemmas `s1_family`–`s6_family` (`gwTerms_DG`).
* `inC_rest`, `inC_compl_rest`, `chiq_rest`, `chiq_compl_rest`, `gwA_chi`, `rest_gwG`, `gwTerms_DG`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SmallFieldDecay CompressedInverse WalkIdentities

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "DD" => S.ef ⁻¹' ΩD
local notation "cl" => LinearMap.toContinuousLinearMap
local notation "RY" Y => restCLM S N (⋃ y ∈ Y, (blockOf y : Set (Site (SequenceAverages.N0 S))))

omit [NeZero N] in
/-- **`χ` is the restriction to the blocks of `Y^in(□)`** on functions vanishing off `𝐁`. -/
lemma inC_rest (q : Cube S hM hR) {g : Fine → Mat} (hg : ∀ x, x ∉ detB S.toDomSeq → g x = 0) :
    hmulL (inC hM hR (q := q)) g = restCLM S N (⋃ y ∈ YinC q, (blockOf y : Set Fine)) g := by
  funext x
  show (((inC hM hR (q := q) x : ℝ) : ℂ) • g x) = _
  rw [restCLM_apply]
  by_cases hx : x ∈ detB S.toDomSeq
  · rw [mem_blocks_iff hx]
    unfold inC
    by_cases h : dist (S.ef x) (cubeC hM hR (q := q)) ≤ sM S q.1
    · rw [if_pos h, if_pos (show (⟨x, hx⟩ : Bp S) ∈ YinC q from h)]
      simp
    · rw [if_neg h, if_neg (show (⟨x, hx⟩ : Bp S) ∉ YinC q from h)]
      simp
  · rw [hg x hx]
    simp

omit [NeZero N] in
/-- **`1 - χ` is the restriction to the blocks of `Y^out(□)`** on functions vanishing off `𝐁`. -/
lemma inC_compl_rest (q : Cube S hM hR) {g : Fine → Mat} (hg : ∀ x, x ∉ detB S.toDomSeq → g x = 0) :
    (1 - hmulL (inC hM hR (q := q)) : Op) g = restCLM S N (⋃ y ∈ YoutC q, (blockOf y : Set Fine)) g := by
  funext x
  show g x - (((inC hM hR (q := q) x : ℝ) : ℂ) • g x) = _
  rw [restCLM_apply]
  by_cases hx : x ∈ detB S.toDomSeq
  · rw [mem_blocks_iff hx]
    unfold inC
    by_cases h : dist (S.ef x) (cubeC hM hR (q := q)) ≤ sM S q.1
    · rw [if_pos h, if_neg (show ¬ (⟨x, hx⟩ : Bp S) ∈ YoutC q from fun h' => h' h)]
      simp
    · rw [if_neg h, if_pos (show (⟨x, hx⟩ : Bp S) ∈ YoutC q from h)]
      simp
  · rw [hg x hx]
    simp

/-- **`χ_□` is the restriction to the blocks of `{χ_□ ≠ 0}`** on functions vanishing off `𝐁`. -/
lemma chiq_rest (q : Cube S hM hR) {g : Fine → Mat} (hg : ∀ x, x ∉ detB S.toDomSeq → g x = 0) :
    chiq hM hR q g =
      restCLM S N (⋃ y ∈ {y : Bp S | WalkLocal.chiC hM hR (q := q) y.1 ≠ 0}, (blockOf y : Set Fine)) g :=
  (optR_chi1 q hg).symm

/-- **`1 - χ_□` is the restriction to the blocks of `{χ_□ = 0}`** on functions vanishing off `𝐁`. -/
lemma chiq_compl_rest (q : Cube S hM hR) {g : Fine → Mat} (hg : ∀ x, x ∉ detB S.toDomSeq → g x = 0) :
    (1 - chiq hM hR q : Op) g =
      restCLM S N (⋃ y ∈ {y : Bp S | WalkLocal.chiC hM hR (q := q) y.1 = 0}, (blockOf y : Set Fine)) g :=
  (optR_chi0 q hg).symm

/-- **`𝒜_□χ = 𝒜_□`.** -/
lemma gwA_chi {G : GaugeGroup N} (hG : G.LieInput) (κ : Fin 4) (U : Config N (SequenceAverages.N0 S))
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (g : Fine → Mat) :
    gwA hme heM hD hG κ U hq (hmulL (inC hM hR (q := q)) g) = gwA hme heM hD hG κ U hq g := by
  have hχ : hmulL (inC hM hR (q := q)) (hmulL (inC hM hR (q := q)) g) = hmulL (inC hM hR (q := q)) g := by
    funext z
    show hmul (inC hM hR (q := q)) (hmul (inC hM hR (q := q)) g) z = hmul (inC hM hR (q := q)) g z
    rw [hmul_hmul]
    congr 1
    funext w
    exact inC_idem hM hR w
  show (DdL true U κ * ((piF0 hG Set.univ : Op) * Gqaop hM hR hme heM hD hq U) * Qsd S U)
      (hmulL (inC hM hR (q := q)) (hmulL (inC hM hR (q := q)) g)) =
    (DdL true U κ * ((piF0 hG Set.univ : Op) * Gqaop hM hR hme heM hD hq U) * Qsd S U)
      (hmulL (inC hM hR (q := q)) g)
  rw [hχ]

omit [NeZero N] in
/-- **`1_{Y^h(□)}𝒢_□ = 𝒢_□`** (`3 ≤ m_M`, `L ≥ 4`). -/
lemma rest_gwG (hM3 : 3 ≤ S.mM) (hL4 : 4 ≤ S.L) [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (J : Form1 N (SequenceAverages.N0 S)) :
    restCLM S N (⋃ y ∈ YhG q, (blockOf y : Set Fine)) (gwG hG hM hR hme heM hD U q J) =
      gwG hG hM hR hme heM hD U q J := by
  funext x
  rw [restCLM_apply]
  split_ifs with h
  · rfl
  · by_contra hne
    exact h (gwG_YhG hme heM hD hM3 hL4 hG U hq J (Ne.symm hne))

/-- **`D_κ gwTerms 𝒢_□` as the sum of the products of (G4)–(G12)**, at links and transports in `G^c` with
`Δ'_𝖺(𝐔)` invertible. -/
theorem gwTerms_DG (hM3 : 3 ≤ S.mM) (hL4 : 4 ≤ S.L) {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (hUc : ∀ μ x, U μ x ∈ G.complexified)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S U y x ∈ G.complexified)
    (hΔ : IsUnit (CompressedInverse.ckern (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq U (Wf S U)))) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (κ : Fin 4) :
    (cl (DdL true U κ * gwTerms hG hM hR hme heM hD U hq)).comp (cl (gwG hG hM hR hme heM hD U q)) =
      -(((cl (DdL true U κ * (piF0 hG Set.univ * Gaop ΩD U))).comp ((cl (gwZP hme heM hD hq U)).comp
          ((cl (blockSiteInverse hG S DD U)).comp ((RY (YinC q)).comp
            (cl (Qd S U * (piF0 hG Set.univ * Gaop ΩD U))))))).comp (cl (gwG hG hM hR hme heM hD U q))) +
        ((cl (gwA hme heM hD hG κ U hq)).comp ((cl (blockSiteInverse hG S DD U)).comp
          ((cl (gwRho1 hG hM hR hme heM hD U q)).comp (cl (Qd S U * (piF0 hG Set.univ * Gaop ΩD U)))))).comp
          (cl (gwG hG hM hR hme heM hD U q)) +
        ((cl (gwA hme heM hD hG κ U hq)).comp ((cl (blockSiteInverse hG S DD U)).comp
          ((RY {y : Bp S | WalkLocal.chiC hM hR (q := q) y.1 ≠ 0}).comp
            ((cl (Qd S U * (piF0 hG Set.univ * Gaop ΩD U))).comp ((cl (Gaop ΩD U)).comp
              ((cl (gwZR hme heM hD hG hq U)).comp (cl (Qd S U * (piF0 hG Set.univ * Gaop ΩD U))))))))).comp
          (cl (gwG hG hM hR hme heM hD U q)) +
        ((cl (gwA hme heM hD hG κ U hq)).comp ((cl (blockSiteInverse hG S DD U)).comp
          ((RY {y : Bp S | WalkLocal.chiC hM hR (q := q) y.1 ≠ 0}).comp
            ((cl (Qd S U * (piF0 hG Set.univ * Gaop ΩD U))).comp
              ((cl (gwZR2 hme heM hD hG hq U)).comp (cl (Qd S U * (piF0 hG Set.univ * Gaop ΩD U)))))))).comp
          (cl (gwG hG hM hR hme heM hD U q)) -
        ((cl (gwA hme heM hD hG κ U hq)).comp ((RY (YinC q)).comp ((cl (blockSiteInverse hG S DD U)).comp
          ((RY {y : Bp S | WalkLocal.chiC hM hR (q := q) y.1 = 0}).comp
            ((cl (Qd S U * (piF0 hG Set.univ * Gaop ΩD U))).comp ((cl (piF0 hG Set.univ * Gaop ΩD U)).comp
              ((cl (gwQ1E hme heM hD hG U q)).comp (cl (Qd S U * (piF0 hG Set.univ * Gaop ΩD U)))))))))).comp
          (cl (gwG hG hM hR hme heM hD U q)) -
        (cl (gwB hme heM hD hG κ U hq)).comp ((cl (piF0 hG Set.univ * Gaop ΩD U)).comp
          (cl (gwZU hme heM hD hG hq U))) +
        ((cl (DdL true U κ * (piF0 hG Set.univ * Gaop ΩD U) * Qsd S U)).comp ((RY (YoutC q)).comp
          ((cl (blockSiteInverse hG S DD U)).comp ((ContinuousLinearMap.id ℂ (Fine → Mat)).comp
            ((cl (Qd S U * (piF0 hG Set.univ * Gaop ΩD U))).comp ((RY (YhG q)).comp (RY (YhG q)))))))).comp
          (cl (gwG hG hM hR hme heM hD U q)) +
        ((cl (DdL true U κ * (piF0 hG Set.univ * Gaop ΩD U) * Qsd S U)).comp ((RY (YinC q)).comp
          ((cl (blockSiteInverse hG S DD U)).comp ((RY (YoutC q)).comp
            ((cl (Qd S U * (piF0 hG Set.univ * Gaop ΩD U))).comp ((RY (YhG q)).comp (RY (YhG q)))))))).comp
          (cl (gwG hG hM hR hme heM hD U q)) -
        cl (gwT5 hme heM hD hG κ U hq) := by
  have hQv : ∀ v : Fine → Mat, ∀ x, x ∉ detB S.toDomSeq → Qd S U v x = 0 := fun v x hx => Qd_vanish U v hx
  have hCv : ∀ v : Fine → Mat, ∀ x, x ∉ detB S.toDomSeq → blockSiteInverse hG S DD U v x = 0 :=
    fun v x hx => blockSiteInverse_off hG U v hx
  have e1 : ∀ v, hmulL (inC hM hR (q := q)) (Qd S U v) = (RY (YinC q)) (Qd S U v) := fun v => inC_rest q (hQv v)
  have e2 : ∀ v, hmulL (inC hM hR (q := q)) (blockSiteInverse hG S DD U v) =
      (RY (YinC q)) (blockSiteInverse hG S DD U v) := fun v => inC_rest q (hCv v)
  have e3 : ∀ v, Qd S U v - hmulL (inC hM hR (q := q)) (Qd S U v) = (RY (YoutC q)) (Qd S U v) :=
    fun v => inC_compl_rest q (hQv v)
  have e4 : ∀ v, blockSiteInverse hG S DD U v - hmulL (inC hM hR (q := q)) (blockSiteInverse hG S DD U v) =
      (RY (YoutC q)) (blockSiteInverse hG S DD U v) := fun v => inC_compl_rest q (hCv v)
  have e5 : ∀ v, chiq hM hR q (Qd S U v) = (RY {y : Bp S | WalkLocal.chiC hM hR (q := q) y.1 ≠ 0}) (Qd S U v) :=
    fun v => chiq_rest q (hQv v)
  have e6 : ∀ v, Qd S U v - chiq hM hR q (Qd S U v) =
      (RY {y : Bp S | WalkLocal.chiC hM hR (q := q) y.1 = 0}) (Qd S U v) := fun v => chiq_compl_rest q (hQv v)
  have e7 : ∀ v, gwA hme heM hD hG κ U hq ((RY (YinC q)) (blockSiteInverse hG S DD U v)) =
      gwA hme heM hD hG κ U hq (blockSiteInverse hG S DD U v) := fun v => by
    rw [← e2, gwA_chi]
  have e8 : ∀ J, (RY (YhG q)) (gwG hG hM hR hme heM hD U q J) = gwG hG hM hR hme heM hD U q J :=
    fun J => rest_gwG hme heM hD hM3 hL4 hG U hq J
  have e9 : ∀ J, gwZU hme heM hD hG hq U J =
      (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Gqaop hM hR hme heM hD hq U)
        (gwG hG hM hR hme heM hD U q J) := fun J => rfl
  have e10 : ∀ J, gwT5 hme heM hD hG κ U hq J =
      (DdL true U κ * gwT5op hme heM hD hG U hq) (gwG hG hM hR hme heM hD U q J) := fun J => rfl
  have e3' : ∀ v, Qd S U v - (RY (YinC q)) (Qd S U v) = (RY (YoutC q)) (Qd S U v) := fun v => by
    rw [← e1, e3]
  have e4' : ∀ v, blockSiteInverse hG S DD U v - (RY (YinC q)) (blockSiteInverse hG S DD U v) =
      (RY (YoutC q)) (blockSiteInverse hG S DD U v) := fun v => by
    rw [← e2, e4]
  have e6' : ∀ v, Qd S U v - (RY {y : Bp S | WalkLocal.chiC hM hR (q := q) y.1 ≠ 0}) (Qd S U v) =
      (RY {y : Bp S | WalkLocal.chiC hM hR (q := q) y.1 = 0}) (Qd S U v) := fun v => by
    rw [← e5, e6]
  rw [gwTerms_D hme heM hD hG U hUc hWS hΔ hq κ]
  refine ContinuousLinearMap.ext fun J => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.coe_comp', Function.comp_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, Module.End.mul_apply, Module.End.one_apply,
    ContinuousLinearMap.id_apply, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e3', e4', e6']

end WalkFamilies
end CoreLean

end
