module

public import CoreLean.StepSumCont
public import CoreLean.StepGain
public import CoreLean.WilsonLoop.Core.OldTermDomain
public import CoreLean.WilsonLoop.Core.DerivedFamily

@[expose] public section

/-!
# Open Classes of Pairs for the Second Family of Terms

The terms of the second family are defined on the pairs of the constructions (Core, `def:derived-terms`), and not on the whole spaces `𝔘^c_j(X; α₀, α₁)`. A step
reads them at the restrictions of its arguments and at the moved pairs over these. This file defines, by recursion on the scale, classes of pairs with a gauge field
which are open, contain the pairs of the constructions, and are closed under these operations: a pair on `X` belongs to the class of the scale `m` if it lies in a
given open class `𝒟_m` (the pairs at which the collected `𝐑`-terms are defined), and if for every scale `1 ⩽ j < m` and every domain `Y ⊆ X` of `𝐃_j` all moved
pairs over its restriction to `Y` lie in the class of the scale `j`.

## Main Statements

* `IsPairClass`: open classes, invariant under the transformations with values in `G`, which read the second entry at the interior bonds only.
* `moveArgs`: the pairs all whose moves lie in a class; `IsPairClass.moveArgs`: **they form an open class**, by compactness of the set of the moves.
* `pairClass`, `isPairClass_pairClass`: the recursion.
* `joined_mem_pairClass`, `IsMoveBase.mem_moveArgs`: **the class contains the pairs of the constructions**, and the bases of the moves are among the pairs all whose
  moves lie in it.
-/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField SequenceIndex

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- The classes of pairs with a gauge field, one for each set. -/
abbrev RealPairSets (S : SeqDom) (N : ℕ) := ∀ X : Set (Tor (ellT S.L S.mT)), Set (RetainedSmallField.PairOn (N := N) S X × SupportedConfig S (fineSet S X) N)

/-- **An open class of pairs with a gauge field.** -/
structure IsPairClass (G : GaugeGroup N) (𝒪 : RealPairSets S N) : Prop where
  /-- The class is open in the first component, among the pairs with values in `G^c` and `𝔤^c`. -/
  nhds : ∀ X q U, (q, U) ∈ 𝒪 X → q ∈ PairManifold S G X → ∀ᶠ q' in 𝓝 q, q' ∈ PairManifold S G X → (q', U) ∈ 𝒪 X
  gauge : ∀ X q U, (q, U) ∈ 𝒪 X → ∀ w : Fine → GLN, (∀ x, w x ∈ G.carrier) → (gaugePair S w q, supportGauge U w) ∈ 𝒪 X
  interior : ∀ X q U, (q, U) ∈ 𝒪 X → ∀ q' : RetainedSmallField.PairOn (N := N) S X, q'.1 = q.1 →
    (∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 → q'.2 b = q.2 b) → (q', U) ∈ 𝒪 X

/-- **The pairs over which every moved pair lies in the class**, for the fields of a move at the scale `m` with numbers at most `h`. -/
def moveArgs {hG : G.LieInput} (Q : PairSetting hG S) (m : ℕ) (h : ℝ) (𝒪 : RealPairSets S N) : RealPairSets S N := fun X =>
  {p | ∀ (A : Forms) (ψ : Form0 N (SequenceAverages.N0 S)), IsMoveField Q m X (supportedConfigValue S (fineSet S X) p.2) h A ψ → (movedPair S hG p.1 A ψ, p.2) ∈ 𝒪 X}

/-! ### The moved pairs -/

/-- The moved pairs over a pair with values in `G^c` and `𝔤^c` have such values. -/
theorem movedPair_mem_pairManifold (hG : G.LieInput) {X : Set Torus} {q : RetainedSmallField.PairOn (N := N) S X} (hq : q ∈ PairManifold S G X) {A : Forms}
    {ψ : Form0 N (SequenceAverages.N0 S)} (hA : ∀ μ x, A μ x ∈ G.lieC) (hψ : ∀ x, ψ x ∈ G.lieC) : movedPair S hG q A ψ ∈ PairManifold S G X := by
  have hV : ∀ μ x, pairConfig S q μ x ∈ G.complexified := pairConfig_mem S fun b => (hq b).1
  have hE : ∀ μ x, expMul (aC S) A (pairConfig S q) μ x ∈ G.complexified := expMul_mem (aC S) hG hV hA
  refine fun b => ⟨?_, ?_⟩
  · have e : (movedPair S hG q A ψ).1 b = expMul (aC S) A (pairConfig S q) b.val.1 b.val.2 := by
      show expU (Complex.I • (((a0 S : ℝ) : ℂ) • A b.val.1 b.val.2)) * _ = expU ((Complex.I * aC S) • A b.val.1 b.val.2) * _
      rw [mul_smul]
    rw [e]
    exact hE _ _
  · show movedSecond S hG (pairConfig S q) (formValue S X q.2) A ψ b.val.1 b.val.2 ∈ G.lieC
    rw [movedSecond_eq, formValue_on S _ b.2]
    exact (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem (hq b).2
      ((G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem (GaugeGroup.Ad_mem_lieC hG (hV _ _) (hψ _)) (hψ _))))
      ((G.lieCSubmodule hG).sub_mem (current_mem (aC S) hG hE _ _) (current_mem (aC S) hG hV _ _))

/-- The current depends continuously on the configuration. -/
theorem continuous_current_config (hG : G.LieInput) (μ : Fin 4) (x : Fine) : Continuous fun U : Cfg => current (aC S) hG U μ x :=
  (continuous_apply (⟨(μ, x), mem_univ _, mem_univ _⟩ : XBonds S (univ : Set Torus))).comp
    (continuous_snd.comp (continuous_pairCoords (S := S) hG univ continuous_id))

/-- The moved pair depends continuously on the pair and on the fields. -/
theorem continuous_movedPair (hG : G.LieInput) (X : Set Torus) :
    Continuous fun t : RetainedSmallField.PairOn (N := N) S X × (Forms × Form0 N (SequenceAverages.N0 S)) => movedPair S hG t.1 t.2.1 t.2.2 := by
  have hc : Continuous fun t : RetainedSmallField.PairOn (N := N) S X × (Forms × Form0 N (SequenceAverages.N0 S)) => pairConfig S t.1 :=
    (supportedConfigValue_continuous (S := S) (fineSet S X)).comp (continuous_fst.comp continuous_fst)
  have hcb : ∀ μ x, Continuous fun t : RetainedSmallField.PairOn (N := N) S X × (Forms × Form0 N (SequenceAverages.N0 S)) => pairConfig S t.1 μ x := fun μ x =>
    (continuous_apply x).comp ((continuous_apply μ).comp hc)
  have hA : ∀ μ x, Continuous fun t : RetainedSmallField.PairOn (N := N) S X × (Forms × Form0 N (SequenceAverages.N0 S)) => t.2.1 μ x := fun μ x =>
    (continuous_apply x).comp ((continuous_apply μ).comp (continuous_fst.comp continuous_snd))
  have hψ : ∀ x, Continuous fun t : RetainedSmallField.PairOn (N := N) S X × (Forms × Form0 N (SequenceAverages.N0 S)) => t.2.2 x := fun x =>
    (continuous_apply x).comp (continuous_snd.comp continuous_snd)
  have hE : Continuous fun t : RetainedSmallField.PairOn (N := N) S X × (Forms × Form0 N (SequenceAverages.N0 S)) => expMul (aC S) t.2.1 (pairConfig S t.1) :=
    continuous_pi fun μ => continuous_pi fun x => (continuous_expU.comp ((hA μ x).const_smul (Complex.I * aC S))).mul (hcb μ x)
  refine Continuous.prodMk (continuous_pi fun b => ?_) (continuous_pi fun b => ?_)
  · exact (continuous_expU.comp (((hA b.val.1 b.val.2).const_smul ((a0 S : ℝ) : ℂ)).const_smul Complex.I)).mul (hcb b.val.1 b.val.2)
  · have e : ∀ t : RetainedSmallField.PairOn (N := N) S X × (Forms × Form0 N (SequenceAverages.N0 S)), (movedPair S hG t.1 t.2.1 t.2.2).2 b =
        t.1.2 b + D0 (aC S) (pairConfig S t.1) t.2.2 b.val.1 b.val.2 +
          (current (aC S) hG (expMul (aC S) t.2.1 (pairConfig S t.1)) b.val.1 b.val.2 - current (aC S) hG (pairConfig S t.1) b.val.1 b.val.2) := by
      intro t
      show movedSecond S hG (pairConfig S t.1) (formValue S X t.1.2) t.2.1 t.2.2 b.val.1 b.val.2 = _
      rw [movedSecond_eq, formValue_on S _ b.2]
    refine Continuous.congr ?_ fun t => (e t).symm
    refine Continuous.add (Continuous.add ((continuous_apply b).comp (continuous_snd.comp continuous_fst)) ?_)
      (((continuous_current_config hG _ _).comp hE).sub ((continuous_current_config hG _ _).comp hc))
    show Continuous fun t : RetainedSmallField.PairOn (N := N) S X × (Forms × Form0 N (SequenceAverages.N0 S)) =>
      (aC S)⁻¹ • (Ad (pairConfig S t.1 b.val.1 b.val.2) (t.2.2 (b.val.2 + unit _ b.val.1)) - t.2.2 b.val.2)
    exact ((((Units.continuous_val.comp (hcb _ _)).mul (hψ _)).mul (Units.continuous_coe_inv.comp (hcb _ _))).sub (hψ _)).const_smul ((aC S)⁻¹)

omit [NeZero N] in
/-- The moved pairs over two pairs, with fields which agree on the set, agree but for the second entry off the interior bonds. -/
theorem movedPair_congr (hG : G.LieInput) {X : Set Torus} {q q' : RetainedSmallField.PairOn (N := N) S X} (h1 : q'.1 = q.1)
    (h2 : ∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 → q'.2 b = q.2 b) {A A' : Forms} {ψ ψ' : Form0 N (SequenceAverages.N0 S)}
    (hA : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → A' μ x = A μ x) (hψ : ∀ x ∈ fineSet S X, ψ' x = ψ x) :
    (movedPair S hG q' A' ψ').1 = (movedPair S hG q A ψ).1 ∧
      ∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 → (movedPair S hG q' A' ψ').2 b = (movedPair S hG q A ψ).2 b := by
  have hc : pairConfig S q' = pairConfig S q := congrArg (supportedConfigValue S (fineSet S X)) h1
  refine ⟨funext fun b => ?_, fun b hb => ?_⟩
  · show expU (Complex.I • (((a0 S : ℝ) : ℂ) • A' b.val.1 b.val.2)) * pairConfig S q' b.val.1 b.val.2 =
      expU (Complex.I • (((a0 S : ℝ) : ℂ) • A b.val.1 b.val.2)) * pairConfig S q b.val.1 b.val.2
    rw [hc, hA _ _ b.2]
  · show movedSecond S hG (pairConfig S q') (formValue S X q'.2) A' ψ' b.val.1 b.val.2 = movedSecond S hG (pairConfig S q) (formValue S X q.2) A ψ b.val.1 b.val.2
    have e1 : current (aC S) hG (expMul (aC S) A' (pairConfig S q)) b.val.1 b.val.2 = current (aC S) hG (expMul (aC S) A (pairConfig S q)) b.val.1 b.val.2 :=
      RetainedSmallField.current_local S hG _ _ _ _ fun c hc => by
        show expU ((Complex.I * aC S) • A' c.1 c.2) * _ = expU ((Complex.I * aC S) • A c.1 c.2) * _
        rw [hA _ _ (nbhd_mem S hb hc)]
    have e2 : D0 (aC S) (pairConfig S q) ψ' b.val.1 b.val.2 = D0 (aC S) (pairConfig S q) ψ b.val.1 b.val.2 := by
      show (aC S)⁻¹ • (Ad _ (ψ' (b.val.2 + unit _ b.val.1)) - ψ' b.val.2) = (aC S)⁻¹ • (Ad _ (ψ (b.val.2 + unit _ b.val.1)) - ψ b.val.2)
      rw [hψ _ b.2.1, hψ _ b.2.2]
    rw [hc, movedSecond_eq, movedSecond_eq, e1, e2, formValue_on S _ b.2, formValue_on S _ b.2, h2 b hb]

/-! ### The fields of the moves -/

omit [NeZero N] in
/-- The functions with Hölder number at most `h` form a closed set. -/
theorem isClosed_holder0On (X : Set Torus) (m : ℕ) (U : Cfg) (β : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    IsClosed {ψ : Form0 N (SequenceAverages.N0 S) | holder0On S X m U β ψ ≤ h} := by
  have e : {ψ : Form0 N (SequenceAverages.N0 S) | holder0On S X m U β ψ ≤ h} = ⋂ (x) (x') (γ : List (Bond (SequenceAverages.N0 S)))
      (_ : pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ X) (_ : x ≠ x') (_ : Blocks.d1 x x' ≤ S.L ^ m) (_ : Transports.IsShortest x x' γ),
      {ψ : Form0 N (SequenceAverages.N0 S) | ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ m) ^ (-β) * ‖Ad (U.hol γ) (ψ x') - ψ x‖ ≤ h} := by
    ext ψ
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact (holderNormOn_le_iff hh).trans ⟨fun k => k (), fun k _ => k⟩
  rw [e]
  refine isClosed_iInter fun x => isClosed_iInter fun x' => isClosed_iInter fun γ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le (continuous_const.mul (Continuous.norm ?_)) continuous_const
  exact ((continuous_const.mul (continuous_apply x')).mul continuous_const).sub (continuous_apply x)

open Classical in
/-- The fields of a move, cut off outside the set. -/
def cutMove (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) (k : Form1 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S)) :
    Form1 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) :=
  (fun μ x => if x ∈ bondsOf (fineSet S X) μ then k.1 μ x else 0, fun x => if x ∈ fineSet S X then k.2 x else 0)

/-- **The fields of the moves on `X`, cut off outside `X`, lie in a compact set of such fields.** -/
theorem exists_isCompact_moves {hG : G.LieInput} (Q : PairSetting hG S) (m : ℕ) (X : Set Torus) (V : Cfg) (h : ℝ)
    (hN : 2 * (S.L ^ m + 2) < SequenceAverages.N0 S) :
    ∃ 𝒦 : Set (Forms × Form0 N (SequenceAverages.N0 S)), IsCompact 𝒦 ∧ (∀ k ∈ 𝒦, IsMoveField Q m X V h k.1 k.2) ∧
      ∀ A ψ, IsMoveField Q m X V h A ψ → cutMove S X (A, ψ) ∈ 𝒦 := by
  classical
  have hsn := Lattices.sp_pos (k := S.k) S.Lpos m
  have hsn2 : 0 < sp S.L S.k m ^ 2 := by positivity
  by_cases hh : 0 ≤ h
  swap
  · refine ⟨∅, isCompact_empty, fun k hk => hk.elim, fun A ψ hA => (hh ?_).elim⟩
    exact (mul_nonneg hsn2.le (supOn_nonneg fun _ => norm_nonneg _)).trans hA.fun_sup
  have hcl : IsClosed (G.lieCSubmodule hG : Set Mat) := Submodule.isClosed_of_finiteDimensional _
  refine ⟨{k | IsMoveField Q m X V h k.1 k.2} ∩ closedBall 0 (max (h / sp S.L S.k m) (h / sp S.L S.k m ^ 2)), ?_, fun k hk => hk.1, fun A ψ hA => ⟨?_, ?_⟩⟩
  · refine (isCompact_closedBall _ _).inter_left ?_
    have e : {k : Forms × Form0 N (SequenceAverages.N0 S) | IsMoveField Q m X V h k.1 k.2} =
        ((⋂ μ, ⋂ x, {k : Forms × Form0 N (SequenceAverages.N0 S) | k.1 μ x ∈ (G.lieCSubmodule hG : Set Mat)}) ∩ ⋂ x, {k : Forms × Form0 N (SequenceAverages.N0 S) | k.2 x ∈ (G.lieCSubmodule hG : Set Mat)}) ∩
          (Prod.fst ⁻¹' {H : Forms | FieldBounds S X m V Q.βd h H} ∩ ((⋂ x ∈ fineSet S X, {k : Forms × Form0 N (SequenceAverages.N0 S) | ‖k.2 x‖ ≤ h / sp S.L S.k m ^ 2}) ∩
            Prod.snd ⁻¹' {ψ : Form0 N (SequenceAverages.N0 S) | holder0On S X m V Q.βd ψ ≤ h / sp S.L S.k m ^ 2})) := by
      ext k
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_preimage]
      have e1 : (∀ x ∈ fineSet S X, ‖k.2 x‖ ≤ h / sp S.L S.k m ^ 2) ↔ sp S.L S.k m ^ 2 * sup0On S X k.2 ≤ h := by
        rw [← le_div_iff₀' hsn2]
        exact (supOn_le_iff (P := fun x : Fine => x ∈ fineSet S X) (f := fun x => ‖k.2 x‖) (div_nonneg hh hsn2.le)).symm
      exact ⟨fun k => ⟨⟨k.form_mem, k.fun_mem⟩, k.form, e1.2 k.fun_sup, (le_div_iff₀' hsn2).2 k.fun_holder⟩,
        fun k => ⟨k.1.1, k.1.2, k.2.1, e1.1 k.2.2.1, (le_div_iff₀' hsn2).1 k.2.2.2⟩⟩
    rw [e]
    refine ((isClosed_iInter fun μ => isClosed_iInter fun x => hcl.preimage ((continuous_apply x).comp ((continuous_apply μ).comp continuous_fst))).inter
      (isClosed_iInter fun x => hcl.preimage ((continuous_apply x).comp continuous_snd))).inter (((isClosed_fieldBounds X m V Q.βd h).preimage continuous_fst).inter
      ((isClosed_biInter fun x _ => isClosed_le ((continuous_apply x).comp continuous_snd).norm continuous_const).inter
        ((isClosed_holder0On X m V Q.βd (div_nonneg hh hsn2.le)).preimage continuous_snd)))
  · have hA1 : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → A μ x = (cutMove S X (A, ψ)).1 μ x := fun μ x hx => (ite_eq_left hx).symm
    have hψ1 : ∀ x ∈ fineSet S X, ψ x = (cutMove S X (A, ψ)).2 x := fun x hx => (ite_eq_left hx).symm
    refine ⟨fun μ x => ?_, fun x => ?_, FieldBounds.congr hN hA1 hA.form, sup0On_congr hψ1 ▸ hA.fun_sup, holder0On_congr hN hψ1 ▸ hA.fun_holder⟩
    · show (if x ∈ bondsOf (fineSet S X) μ then A μ x else 0) ∈ G.lieC
      split_ifs
      · exact hA.form_mem μ x
      · exact (G.lieCSubmodule hG).zero_mem
    · show (if x ∈ fineSet S X then ψ x else 0) ∈ G.lieC
      split_ifs
      · exact hA.fun_mem x
      · exact (G.lieCSubmodule hG).zero_mem
  · have h1 : 0 ≤ h / sp S.L S.k m := div_nonneg hh hsn.le
    have h2 : 0 ≤ h / sp S.L S.k m ^ 2 := div_nonneg hh hsn2.le
    rw [mem_closedBall_zero_iff]
    refine norm_prod_le_iff.2 ⟨le_max_of_le_left ?_, le_max_of_le_right ?_⟩
    · refine (pi_norm_le_iff_of_nonneg h1).2 fun μ => (pi_norm_le_iff_of_nonneg h1).2 fun x => ?_
      show ‖(if x ∈ bondsOf (fineSet S X) μ then A μ x else 0)‖ ≤ _
      split_ifs with hx
      · exact (le_div_iff₀' hsn).2 ((mul_le_mul_of_nonneg_left (norm_le_sup1On S A hx) hsn.le).trans hA.form.sup)
      · rw [norm_zero]; exact h1
    · refine (pi_norm_le_iff_of_nonneg h2).2 fun x => ?_
      show ‖(if x ∈ fineSet S X then ψ x else 0)‖ ≤ _
      split_ifs with hx
      · exact (le_div_iff₀' hsn2).2 ((mul_le_mul_of_nonneg_left (le_supOn (P := fun x : Fine => x ∈ fineSet S X) (f := fun x => ‖ψ x‖) hx) hsn2.le).trans hA.fun_sup)
      · rw [norm_zero]; exact h2

/-! ### The arguments of the moves -/

/-- **The pairs all whose moves lie in an open class form an open class.** -/
theorem IsPairClass.moveArgs {hG : G.LieInput} {Q : PairSetting hG S} (hComplex : G.carrier ≤ G.complexified) {m : ℕ} (hm : m ≤ S.k)
    (hN : 4 * (S.L ^ m + 2) < SequenceAverages.N0 S) {h : ℝ} {𝒪 : RealPairSets S N} (h𝒪 : IsPairClass G 𝒪) : IsPairClass G (moveArgs Q m h 𝒪) where
  nhds X q U hq hm' := by
    obtain ⟨𝒦, hK, hK1, hK2⟩ := exists_isCompact_moves Q m X (supportedConfigValue S (fineSet S X) U) h (by omega)
    have h1 := hK.eventually_forall_of_forall_eventually (x₀ := q)
      (P := fun q' k => q' ∈ PairManifold S G X → (movedPair S hG q' k.1 k.2, U) ∈ 𝒪 X ∨ k ∉ 𝒦) fun k hk => by
        have h2 := (continuous_movedPair hG X).continuousAt (x := (q, k))
        have h3 := h2.eventually (h𝒪.nhds X _ U (hq k.1 k.2 (hK1 k hk)) (movedPair_mem_pairManifold hG hm' (hK1 k hk).form_mem (hK1 k hk).fun_mem))
        filter_upwards [h3] with t ht hq'
        by_cases ht2 : t.2 ∈ 𝒦
        · exact .inl (ht (movedPair_mem_pairManifold hG hq' (hK1 _ ht2).form_mem (hK1 _ ht2).fun_mem))
        · exact .inr ht2
    filter_upwards [h1] with q' hq' hm'' A ψ hA
    have h2 := hK2 A ψ hA
    have h3 := (hq' _ h2 hm'').resolve_right (not_not_intro h2)
    obtain ⟨e1, e2⟩ := movedPair_congr hG (q := q') (q' := q') rfl (fun _ _ => rfl) (A := (cutMove S X (A, ψ)).1) (A' := A) (ψ := (cutMove S X (A, ψ)).2)
      (ψ' := ψ) (fun μ x hx => (ite_eq_left hx).symm) fun x hx => (ite_eq_left hx).symm
    exact h𝒪.interior X _ U h3 _ e1 e2
  gauge X q U hq w hw A ψ hA := by
    have hw' : ∀ x, (w x)⁻¹ ∈ G.carrier := fun x => G.carrier.inv_mem (hw x)
    have h1 : IsMoveField Q m X (supportedConfigValue S (fineSet S X) U) h (AdF1 (fun x => (w x)⁻¹) A) (AdF0 (fun x => (w x)⁻¹) ψ) := by
      refine hA.gauge hm hN hw' fun μ x hx => ?_
      show _ = (w x)⁻¹ * supportedConfigValue S (fineSet S X) (supportGauge U w) μ x * ((w (x + unit _ μ))⁻¹)⁻¹
      rw [configValue_on S _ hx, configValue_on S _ hx, supportGauge_apply]
      group
    have h2 := h𝒪.gauge X _ U (hq _ _ h1) w hw
    obtain ⟨e1, e2⟩ := gaugePair_movedPair hG q (AdF1 (fun x => (w x)⁻¹) A) (AdF0 (fun x => (w x)⁻¹) ψ) fun x => hComplex (hw x)
    have e3 : AdF1 w (AdF1 (fun x => (w x)⁻¹) A) = A := funext fun μ => funext fun x => by
      show Ad (w x) (Ad (w x)⁻¹ (A μ x)) = _
      rw [← Ad_mul, mul_inv_cancel, Ad_one]
    have e4 : AdF0 w (AdF0 (fun x => (w x)⁻¹) ψ) = ψ := funext fun x => by
      show Ad (w x) (Ad (w x)⁻¹ (ψ x)) = _
      rw [← Ad_mul, mul_inv_cancel, Ad_one]
    rw [e3, e4] at e1 e2
    exact h𝒪.interior X _ _ h2 _ e1.symm fun b hb => (e2 b hb).symm
  interior X q U hq q' h1 h2 A ψ hA := by
    obtain ⟨e1, e2⟩ := movedPair_congr hG h1 h2 (A := A) (A' := A) (ψ := ψ) (ψ' := ψ) (fun _ _ _ => rfl) fun _ _ => rfl
    exact h𝒪.interior X _ U (hq A ψ hA) _ e1 e2

/-! ### The recursion -/

omit [NeZero N] in
/-- The restriction of pairs is continuous. -/
theorem continuous_restrictPairTo {X Y : Set Torus} (hY : Y ⊆ X) : Continuous fun q : RetainedSmallField.PairOn (N := N) S X => restrictPairTo S X Y q := by
  refine Continuous.prodMk (continuous_pi fun b => ?_) (continuous_pi fun b => ?_)
  · exact (continuous_apply b.val.2).comp ((continuous_apply b.val.1).comp ((supportedConfigValue_continuous (S := S) (fineSet S X)).comp continuous_fst))
  · exact ((continuous_apply (⟨b.val, bond_mem_of_subset S hY b⟩ : XBonds S X)).comp continuous_snd).congr fun q =>
      (formValue_on S q.2 (bond_mem_of_subset S hY b)).symm

omit [NeZero N] in
theorem restrictPairTo_mem_pairManifold {X Y : Set Torus} (hY : Y ⊆ X) {q : RetainedSmallField.PairOn (N := N) S X} (hq : q ∈ PairManifold S G X) :
    restrictPairTo S X Y q ∈ PairManifold S G Y := fun b => by
  have hb := bond_mem_of_subset S hY b
  have e1 : (restrictPairTo S X Y q).1 b = q.1 ⟨b.val, hb⟩ := configValue_on S q.1 hb
  have e2 : (restrictPairTo S X Y q).2 b = q.2 ⟨b.val, hb⟩ := formValue_on S q.2 hb
  rw [e1, e2]
  exact hq _

/-- **The classes of the scales `m`**: a pair on `X` belongs to the class if it lies in `𝒟_m`, and if all the moved pairs over its restrictions to the domains
`Y ⊆ X` of the scales `1 ⩽ j < m` lie in the class of the scale `j`. -/
def pairClass {hG : G.LieInput} (Q : PairSetting hG S) (h : ℝ) (𝒟 : ℕ → RealPairSets S N) (m : ℕ) : RealPairSets S N := fun X =>
  {p | p ∈ 𝒟 m X ∧ ∀ j, ∀ _ : j < m, 1 ≤ j → ∀ Y, Y ⊆ X → IsLocDomain S j Y →
    (restrictPairTo S X Y p.1, restrictRealTo S X Y p.2) ∈ moveArgs Q j h (pairClass Q h 𝒟 j) Y}
termination_by m

theorem mem_pairClass {hG : G.LieInput} {Q : PairSetting hG S} {h : ℝ} {𝒟 : ℕ → RealPairSets S N} {m : ℕ} {X : Set Torus}
    {p : RetainedSmallField.PairOn (N := N) S X × SupportedConfig S (fineSet S X) N} : p ∈ pairClass Q h 𝒟 m X ↔ p ∈ 𝒟 m X ∧ ∀ j, j < m → 1 ≤ j → ∀ Y, Y ⊆ X →
      IsLocDomain S j Y → (restrictPairTo S X Y p.1, restrictRealTo S X Y p.2) ∈ moveArgs Q j h (pairClass Q h 𝒟 j) Y := by
  rw [pairClass]; rfl

/-- **The classes of the recursion are open classes.** -/
theorem isPairClass_pairClass {hG : G.LieInput} {Q : PairSetting hG S} (hComplex : G.carrier ≤ G.complexified) {h : ℝ} {𝒟 : ℕ → RealPairSets S N} {n : ℕ}
    (hn : ∀ j < n, j ≤ S.k ∧ 4 * (S.L ^ j + 2) < SequenceAverages.N0 S) (h𝒟 : ∀ m ≤ n, IsPairClass G (𝒟 m)) :
    ∀ m ≤ n, IsPairClass G (pairClass Q h 𝒟 m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    intro hm
    have hM : ∀ j < m, IsPairClass G (moveArgs Q j h (pairClass Q h 𝒟 j)) := fun j hj =>
      (IH j hj (hj.le.trans hm)).moveArgs hComplex (hn j (hj.trans_le hm)).1 (hn j (hj.trans_le hm)).2
    refine ⟨fun X q U hq hq2 => ?_, fun X q U hq w hw => ?_, fun X q U hq q' h1 h2 => ?_⟩
    · obtain ⟨a, b⟩ := mem_pairClass.1 hq
      have c1 : ∀ j ∈ Set.Iio m, ∀ᶠ q' in 𝓝 q, 1 ≤ j → ∀ Y : Set Torus, Y ⊆ X → IsLocDomain S j Y → q' ∈ PairManifold S G X →
          (restrictPairTo S X Y q', restrictRealTo S X Y U) ∈ moveArgs Q j h (pairClass Q h 𝒟 j) Y := fun j hj => by
        by_cases hj1 : 1 ≤ j
        swap
        · exact Eventually.of_forall fun _ h => (hj1 h).elim
        have c2 : ∀ᶠ q' in 𝓝 q, ∀ Y ∈ {Y : Set Torus | Y ⊆ X ∧ IsLocDomain S j Y}, q' ∈ PairManifold S G X →
            (restrictPairTo S X Y q', restrictRealTo S X Y U) ∈ moveArgs Q j h (pairClass Q h 𝒟 j) Y := by
          refine (Set.Finite.eventually_all (?_ : {Y : Set Torus | Y ⊆ X ∧ IsLocDomain S j Y}.Finite)).2 fun Y hY => ?_
          · exact (locDomains_finite S (hn j (hj.trans_le hm)).1).subset fun Y hY => hY.2
          · filter_upwards [((continuous_restrictPairTo hY.1).continuousAt (x := q)).eventually
              ((hM j hj).nhds Y _ _ (b j hj hj1 Y hY.1 hY.2) (restrictPairTo_mem_pairManifold hY.1 hq2))] with q' h3 h4
            exact h3 (restrictPairTo_mem_pairManifold hY.1 h4)
        exact c2.mono fun q' h3 _ Y hY1 hY2 => h3 Y ⟨hY1, hY2⟩
      filter_upwards [(h𝒟 m hm).nhds X q U a hq2, (Set.Finite.eventually_all (Set.finite_Iio m)).2 c1] with q' h1 h2 h3
      exact mem_pairClass.2 ⟨h1 h3, fun j hj hj1 Y hY hYl => h2 j hj hj1 Y hY hYl h3⟩
    · obtain ⟨a, b⟩ := mem_pairClass.1 hq
      refine mem_pairClass.2 ⟨(h𝒟 m hm).gauge X q U a w hw, fun j hj hj1 Y hY hYl => ?_⟩
      show (restrictPairTo S X Y (gaugePair S w q), restrictRealTo S X Y (supportGauge U w)) ∈ _
      rw [restrictPairTo_gaugePair hY, WalkFamilies.restrictRealTo_supportGauge hY]
      exact (hM j hj).gauge Y _ _ (b j hj hj1 Y hY hYl) w hw
    · obtain ⟨a, b⟩ := mem_pairClass.1 hq
      refine mem_pairClass.2 ⟨(h𝒟 m hm).interior X q U a q' h1 h2, fun j hj hj1 Y hY hYl => ?_⟩
      refine (hM j hj).interior Y _ _ (b j hj hj1 Y hY hYl) _ ?_ fun b hb => ?_
      · show restrictSupport S (fineSet S Y) (supportedConfigValue S (fineSet S X) q'.1) = _
        rw [h1]; rfl
      · have hb' := bond_mem_of_subset S hY b
        exact (formValue_on S q'.2 hb').trans ((h2 ⟨b.val, hb'⟩ (WalkFamilies.isInteriorBond_mono (preimage_mono hY) hb)).trans (formValue_on S q.2 hb').symm)

/-! ### The pairs of the constructions -/

variable {hG : G.LieInput} {Q : PairSetting hG S} {ρ : StepRadii} {r₀ r₁ c α₀ α₁ h : ℝ} {𝓡 𝓡₀ : Set (Root S N)} {𝒟 : ℕ → RealPairSets S N}

/-- The bases of the moves at a scale `j` are arguments, if the pairs of the constructions at this scale lie in the class. -/
theorem IsMoveBase.mem_moveArgs_of (hComplex : G.carrier ≤ G.complexified) {j : ℕ} {𝒪 : RealPairSets S N} (h𝒪 : IsPairClass G 𝒪)
    (hd : IsDerivedNumbers S N ρ r₀ r₁ c j α₀ α₁) (hh : h ≤ c * r₀)
    (hJ : ∀ (X : Set Torus) (p : PairData S N × BaseForms N S), JoinedToReal G {p | IsDeepPair Q ρ r₀ r₁ c 𝓡 𝓡₀ j X p} p →
      (restrictPair S X p.1.Ub p.1.J, restrictSupport S (fineSet S X) p.1.U) ∈ 𝒪 X) {X : Set Torus} {P : PairData S N}
    (hP : IsMoveBase Q ρ r₀ r₁ c 𝓡 𝓡₀ j X P) :
    (restrictPair S X P.Ub P.J, restrictSupport S (fineSet S X) P.U) ∈ moveArgs Q j h 𝒪 X := fun A ψ hA => by
  have hA' : IsMoveField Q j X P.U (c * r₀) A ψ := by
    have hU : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) P.U) μ x = P.U μ x :=
      supportedConfigValue_restrict_apply X P.U
    have h1 : IsMoveField Q j X P.U h A ψ := hA.congr_config hd.torus hU
    exact ⟨h1.form_mem, h1.fun_mem, ⟨h1.form.sup.trans hh, h1.form.grad.trans hh, h1.form.holder.trans hh⟩, h1.fun_sup.trans hh, h1.fun_holder.trans hh⟩
  obtain ⟨e1, e2⟩ := movedPair_eq_move hG P (q := restrictPair S X P.Ub P.J) rfl (fun _ _ => rfl) j P.Ω A ψ
  have h2 : (restrictPair S X (P.move hG j P.Ω X A ψ).Ub (P.move hG j P.Ω X A ψ).J, restrictSupport S (fineSet S X) P.U) ∈ 𝒪 X := by
    cases hP with
    | coarse F m' Y h hk hm hX => exact hJ X _ (h.move_deep hComplex hd.le_L hd.one_le_mM hd.valid hk hm hX hA')
    | root F h => exact hJ X _ (h.move_root hComplex hd.le_L hd.one_le_mM hd.valid hd.scale hd.torus hA')
  exact h𝒪.interior X _ _ h2 _ e1 e2

/-- **The pairs of the constructions lie in the class**, if they lie in the sets `𝒟_m`. -/
theorem joined_mem_pairClass (hComplex : G.carrier ≤ G.complexified) {n : ℕ} (hn : n ≤ S.k) (hd : ∀ j < n, IsDerivedNumbers S N ρ r₀ r₁ c j α₀ α₁)
    (hh : h ≤ c * r₀) (h𝒟 : ∀ m ≤ n, IsPairClass G (𝒟 m))
    (h𝒟J : ∀ m ≤ n, ∀ (X : Set Torus) (p : PairData S N × BaseForms N S), JoinedToReal G {p | IsDeepPair Q ρ r₀ r₁ c 𝓡 𝓡₀ m X p} p →
      (restrictPair S X p.1.Ub p.1.J, restrictSupport S (fineSet S X) p.1.U) ∈ 𝒟 m X) :
    ∀ m ≤ n, ∀ (X : Set Torus) (p : PairData S N × BaseForms N S), JoinedToReal G {p | IsDeepPair Q ρ r₀ r₁ c 𝓡 𝓡₀ m X p} p →
      (restrictPair S X p.1.Ub p.1.J, restrictSupport S (fineSet S X) p.1.U) ∈ pairClass Q h 𝒟 m X := by
  have hO := isPairClass_pairClass (Q := Q) hComplex (h := h) (fun j hj => ⟨(hd j hj).scale, (hd j hj).torus⟩) h𝒟
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    intro hm X p hp
    refine mem_pairClass.2 ⟨h𝒟J m hm X p hp, fun j hj hj1 Y hY hYl => ?_⟩
    have h1 := IsMoveBase.mem_moveArgs_of hComplex (hO j (hj.le.trans hm)) (hd j (hj.trans_le hm)) hh (IH j hj (hj.le.trans hm))
      (P := p.1) (.coarse p.2 m X hp (hm.trans hn) hj hY)
    have hb := fun b : XBonds S Y => bond_mem_of_subset S hY b
    have e1 : restrictPairTo S X Y (restrictPair S X p.1.Ub p.1.J) = restrictPair S Y p.1.Ub p.1.J :=
      Prod.ext (funext fun b => configValue_on S _ (hb b)) (funext fun b => formValue_on S _ (hb b))
    have e2 : restrictRealTo S X Y (restrictSupport S (fineSet S X) p.1.U) = restrictSupport S (fineSet S Y) p.1.U := funext fun b => configValue_on S _ (hb b)
    show (restrictPairTo S X Y (restrictPair S X p.1.Ub p.1.J), restrictRealTo S X Y (restrictSupport S (fineSet S X) p.1.U)) ∈ _
    rw [e1, e2]
    exact h1

end CoreLean.WilsonLoop

end
