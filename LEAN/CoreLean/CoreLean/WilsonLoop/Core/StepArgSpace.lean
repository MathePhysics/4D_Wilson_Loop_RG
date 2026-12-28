module

public import CoreLean.WilsonLoop.Core.JoinedStepFamily
public import CoreLean.WilsonLoop.Core.ArgLayerPair

@[expose] public section

/-!
# The pairs of a step's argument in the space of the new terms

Core, `lem:sets-in-spaces`, in the proof of `thm:step-density`: a new boundary term subtracts the regular terms of the next scale, whose domains are the spaces of
`def:pair-space`. A pair with the bounds of a step's argument lies in such a space on a union `X` of cubes in the last layer, if the bounds hold on a margin about `X`.

* `IsStepArg.divergenceForms`: the forms of the second entry, in the one unit of the layer.
* `exists_stepArg_pairSpace`: the membership, with the gauge field and the form of the argument as the representative.
-/

open Set Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField MultiscaleAverages WalkLocal RetainedUnit WalkFamilies

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput} {Yt Ys : Set (Tor (ellT S.L S.mT))} {βd t n' γ₀ : ℝ} {U : Config N (SequenceAverages.N0 S)}
  {A' : Form1 N (SequenceAverages.N0 S)} {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} {p : Form1 N (SequenceAverages.N0 S)}

omit [NeZero N] in
/-- In the last layer the units of the bounds are those of the scale. -/
theorem sc_eq_of_mem {j : ℕ} (hemp : ∀ i, j < i → S.Ω i = ∅) {X : Set (Tor (ellT S.L S.mT))} (hX : X ⊆ S.Ω j) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ RetainedSmallField.fineSet S X) : S.toDomSeq.sc x = j :=
  le_antisymm (inLayer_sc hemp x).le ((S.toDomSeq.mem_iff x j).1 (S.mem_toDomSeq_Ω.mpr (hX hx)))

/-- **The forms of the second entry of a step's argument** are forms with the numbers `eq:local-divergence-size` in the one unit of the last layer. -/
theorem IsStepArg.divergenceForms (h : IsStepArg hG S Yt Ys βd t n' γ₀ U A' K ψ p) (hβ : 0 ≤ βd) {j : ℕ} (hemp : ∀ i, j < i → S.Ω i = ∅) (hN : 4 * (S.L ^ j + 2) < SequenceAverages.N0 S)
    {X : Set (Tor (ellT S.L S.mT))} (hX : X ⊆ S.Ω j) (hXY : X ⊆ Ys) (hγ : 0 ≤ γ₀) (hK : ∀ μ ν x, K μ ν x ∈ G.lieC) (hψ : ∀ x, ψ x ∈ G.lieC) (hp : ∀ μ x, p μ x ∈ G.lieC)
    (hs : ∀ μ ν x, K ν μ x = -K μ ν x) {U' : Config N (SequenceAverages.N0 S)} (hU : ∀ μ, ∀ x ∈ bondsOf (RetainedSmallField.fineSet S X) μ, U' μ x = U μ x)
    {J : Form1 N (SequenceAverages.N0 S)} (hJ : ∀ μ x, IsInteriorBond S (RetainedSmallField.fineSet S X) μ x → J μ x = (Ds2 (aC S) U K + D0 (aC S) U ψ + p) μ x) :
    DivergenceFormsOn S hG βd X U' j γ₀ J K ψ p := by
  have hs0 := Lattices.sp_pos (k := S.k) S.Lpos j
  have h2 : 0 ≤ γ₀ / sp S.L S.k j ^ 2 := by positivity
  have h3 : 0 ≤ γ₀ / sp S.L S.k j ^ 3 := by positivity
  have hsc := fun x (hx : x ∈ RetainedSmallField.fineSet S X) => sc_eq_of_mem hemp hX hx
  have hsz : ∀ x ∈ RetainedSmallField.fineSet S X, vectorBlockSpacing S x = sp S.L S.k j := fun x hx => by rw [vectorBlockSpacing_eq_sp, hsc x hx]
  have hl : LocalSizeAt X U' βd γ₀ K ψ p := localSizeAt_congr hβ hU (LocalSizeAt.mono hXY hβ h.second)
  refine ⟨fun μ ν x _ _ => hK μ ν x, fun x _ => hψ x, fun μ x _ => hp μ x, fun μ x hx => ?_, ?_, ?_, ?_, ?_, ?_, fun μ ν x _ _ => hs μ ν x⟩
  · rw [hJ μ x hx]
    have e1 : Ds2 (aC S) U K μ x = Ds2 (aC S) U' K μ x := Ds2_congr_stencil (fun ν hν => (hU ν _ ⟨(hx.2 ν hν).2.1, by
      rw [sub_add_cancel]; exact hx.1.1⟩).symm) fun _ _ => ⟨rfl, rfl⟩
    have e2 : D0 (aC S) U ψ μ x = D0 (aC S) U' ψ μ x := by
      unfold D0 Dfw
      rw [hU μ x hx.1]
    change Ds2 (aC S) U K μ x + D0 (aC S) U ψ μ x + p μ x = _
    rw [e1, e2]
  · refine (le_div_iff₀' (pow_pos hs0 2)).1 ((supOn_le_iff h2).2 fun q hq' => (le_div_iff₀' (pow_pos hs0 2)).2 ?_)
    exact hsz _ hq'.2.1 ▸ (hl q.2.2 hq'.2.1).1 q.1 q.2.1 hq'.1 hq'.2
  · refine (le_div_iff₀' (pow_pos hs0 2)).1 ((holderNormOn_le_iff h2).2 fun q x x' Γ hb hx hd' hs' => ?_)
    have hx0 : x ∈ RetainedSmallField.fineSet S X := by
      have h4 := hb.2 (corner_mem_pairBox_left S (squareOffsets_nonempty q.1 q.2) (o := 0) (by simp [squareOffsets]) (fun κ => by simp) (by omega) x x')
      rwa [offSite_zero] at h4
    have hle : holderNormOn S.L j U' βd (fun q : Fin 4 × Fin 4 => K q.1 q.2)
        (fun q y y' => y = x ∧ q.1 ≠ q.2 ∧ pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) y y' ⊆ X) ≤ γ₀ / sp S.L S.k j ^ 2 := by
      have k := (hl x hx0).2.1
      rw [hsz x hx0, hsc x hx0] at k
      exact (le_div_iff₀' (pow_pos hs0 2)).2 k
    exact (holderNormOn_le_iff h2).1 hle q x x' Γ ⟨rfl, hb⟩ hx hd' hs'
  · refine (le_div_iff₀' (pow_pos hs0 2)).1 ((supOn_le_iff h2).2 fun x hx => (le_div_iff₀' (pow_pos hs0 2)).2 ?_)
    exact hsz _ hx ▸ (hl x hx).2.2.1
  · refine (le_div_iff₀' (pow_pos hs0 2)).1 ((holderNormOn_le_iff h2).2 fun q x x' Γ hb hx hd' hs' => ?_)
    have hx0 := (sites_of_box hb (by omega)).1
    have hle : holderNormOn S.L j U' βd (fun _ : Unit => ψ) (fun _ y y' => y = x ∧ pairBox S siteOffsets siteOffsets_nonempty y y' ⊆ X) ≤ γ₀ / sp S.L S.k j ^ 2 := by
      have k := (hl x hx0).2.2.2.1
      rw [hsz x hx0, hsc x hx0] at k
      exact (le_div_iff₀' (pow_pos hs0 2)).2 k
    exact (holderNormOn_le_iff h2).1 hle q x x' Γ ⟨rfl, hb⟩ hx hd' hs'
  · refine (le_div_iff₀' (pow_pos hs0 3)).1 ((supOn_le_iff h3).2 fun q hq' => (le_div_iff₀' (pow_pos hs0 3)).2 ?_)
    exact hsz _ hq'.1.1 ▸ (hl q.2 hq'.1.1).2.2.2.2 q.1 hq'

/-- **`lem:sets-in-spaces` for the bounds of a step's argument**: a pair on a union `X` of cubes in the last layer `Ω_j`, whose configuration is `e^{ia₀A'}U` and whose second
entry has the forms `K`, `ψ`, `p` at the interior bonds, lies in the space of the scale `j` with the representative `(U, A')`, if the bounds hold on a margin about `X`. -/
theorem exists_stepArg_pairSpace (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) {R₀ : SeqDom} (hR₀ : 28 ≤ R₀.L)
    {P₀ : DerivedConstants hG R₀.L} (hP₀ : P₀.Good) {m₁ R₁ : ℕ} (hSize : 2 ≤ R₁ * R₀.L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ c₅ cdl Crm : ℝ, 0 < c₅ ∧ 0 < cdl ∧ 0 < Crm ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      27 ≤ S.R → Q.mc ≤ S.mM → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → m₁ ≤ S.mM → S.L * (R₁ * S.L ^ m₁) ≤ S.L ^ S.mM →
      ∀ {j : ℕ}, j ≤ S.k → (∀ i, j < i → S.Ω i = ∅) → 4 * (S.L ^ j + 2) < SequenceAverages.N0 S → ∀ {X Yt Ys : Set (Tor (ellT S.L S.mT))}, X ⊆ S.Ω j →
        extSet S X ((R₁ * S.L ^ m₁ : ℕ) * sp S.L S.k j) ⊆ Yt → X ⊆ Ys → ∀ {t n' γ₀ : ℝ}, 0 < t → 0 < n' → 0 ≤ γ₀ →
      20 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ S.mM * t ≤ c₅ → (S.L : ℝ) ^ S.mM * (t + n') ≤ cdl → Real.sqrt N * t ≤ 1 / 512 → n' ≤ 1 / 512 →
      ∀ {U : Config N (SequenceAverages.N0 S)} {A' : Form1 N (SequenceAverages.N0 S)} {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)}
        {p : Form1 N (SequenceAverages.N0 S)}, IsStepArg hG S Yt Ys Q.βd t n' γ₀ U A' K ψ p → (∀ μ x, U μ x ∈ G.carrier) → (∀ μ x, A' μ x ∈ G.lieC) →
        (∀ μ ν x, K μ ν x ∈ G.lieC) → (∀ x, ψ x ∈ G.lieC) → (∀ μ x, p μ x ∈ G.lieC) → (∀ μ ν x, K ν μ x = -K μ ν x) →
      ∀ q : RetainedSmallField.PairOn (N := N) S X, (∀ b, q.1 b = expU ((Complex.I * aC S) • A' b.val.1 b.val.2) * U b.val.1 b.val.2) → (∀ b, q.2 b ∈ G.lieC) →
        (∀ b : XBonds S X, IsInteriorBond S (RetainedSmallField.fineSet S X) b.val.1 b.val.2 → q.2 b = (Ds2 (aC S) U K + D0 (aC S) U ψ + p) b.val.1 b.val.2) →
      ∀ α₀ α₁ γ₀' : ℝ, Crm * (t + n') ≤ α₀ → n' ≤ α₁ → γ₀ ≤ γ₀' → PairSpaceRep Q j X α₀ α₁ γ₀' q (restrictSupport S (RetainedSmallField.fineSet S X) U) (restrictForm S X A') := by
  obtain ⟨c₅, cdl, Crm, _, hc₅, hcdl, hCrm, -, hreg⟩ := regular_membership G hG hGc hconn R₀ hR₀ P₀ hP₀ hSize hBox
  refine ⟨c₅, cdl, Crm, hc₅, hcdl, hCrm, ?_⟩
  intro S Q hSL hSame hϱ h27 hmc hM hm₁ hRM j hjk hemp hN X Yt Ys hXj hYt hYs t n' γ₀ ht hn' hγ₀ n1 n2 n3 n4 U A' K ψ p h hU hA hK hψ hp hs q hqU hqJ hqI α₀ α₁ γ₀' a1 a2 a3
  have hs0 := Lattices.sp_pos (k := S.k) S.Lpos j
  have hUv : ∀ μ x, (μ, x) ∈ supportBondSet S (RetainedSmallField.fineSet S X) →
      U μ x = supportedConfigValue S (RetainedSmallField.fineSet S X) (restrictSupport S (RetainedSmallField.fineSet S X) U) μ x := fun μ x hx =>
    (configValue_on S (restrictSupport S (RetainedSmallField.fineSet S X) U) hx).symm
  have hAv : ∀ μ x, (μ, x) ∈ supportBondSet S (RetainedSmallField.fineSet S X) → formValue S X (restrictForm S X A') μ x = A' μ x := fun μ x hx =>
    formValue_on S (restrictForm S X A') hx
  have hsz : ∀ x ∈ RetainedSmallField.fineSet S X, vectorBlockSpacing S x = sp S.L S.k j := fun x hx => by
    rw [vectorBlockSpacing_eq_sp, sc_eq_of_mem hemp hXj hx]
  refine (hreg S Q hSL hSame hϱ h27 hmc hM hm₁ hRM hjk X hXj (γ₀ := γ₀) ht hn' n1 n2 n3 n4 q (restrictSupport S (RetainedSmallField.fineSet S X) U) (restrictForm S X A') U
    (fun μ x _ _ => hU μ x) ((h.mono Q.βd_pos.le hYt subset_rfl).baseFieldBounds ht.le) (fun _ => rfl) (fun b => hA _ _) ?_ ?_ hqJ ?_ hqU).2 α₀ α₁ γ₀' a1 a2 a3
  · refine (le_div_iff₀' hs0).1 ((supOn_le_iff (div_nonneg hn'.le hs0.le)).2 fun q hq => (le_div_iff₀' hs0).2 ?_)
    have k := (h.vector q.2 (hYs hq.1)).1
    rw [hsz _ hq.1] at k
    rw [hAv q.1 q.2 hq]
    exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ => A' μ q.2) q.1) hs0.le).trans k
  · refine (le_div_iff₀' (pow_pos hs0 2)).1 ((supOn_le_iff (div_nonneg hn'.le (pow_pos hs0 2).le)).2 fun q hq => (le_div_iff₀' (pow_pos hs0 2)).2 ?_)
    have e : Transports.gradU (aC S) (supportedConfigValue S (RetainedSmallField.fineSet S X) (restrictSupport S (RetainedSmallField.fineSet S X) U))
        (formValue S X (restrictForm S X A')) (q.1, q.2.1) q.2.2 = Transports.gradU (aC S) U A' (q.1, q.2.1) q.2.2 := by
      change Dfw _ _ q.1 (formValue S X (restrictForm S X A') q.2.1) q.2.2 = Dfw _ U q.1 (A' q.2.1) q.2.2
      unfold Dfw
      rw [← hUv q.1 q.2.2 ⟨hq.1, hq.2.1⟩, hAv q.2.1 q.2.2 ⟨hq.1, hq.2.2.1⟩, hAv q.2.1 _ ⟨hq.2.1, hq.2.2.2⟩]
    have k := (h.vector q.2.2 (hYs hq.1)).2 q.1 q.2.1 ⟨hYs hq.1, hYs hq.2.1, hYs hq.2.2.1, hYs hq.2.2.2⟩
    rw [hsz _ hq.1] at k
    exact (mul_le_mul_of_nonneg_left (congrArg norm e).le (pow_pos hs0 2).le).trans (le_trans (le_add_of_nonneg_left (mul_nonneg hs0.le (norm_nonneg _))) k)
  · exact ⟨hγ₀, _, _, _, h.divergenceForms Q.βd_pos.le hemp hN hXj hYs hγ₀ hK hψ hp hs (fun μ x hx => (hUv μ x hx).symm) fun μ x hx => (formValue_on S q.2 hx.1).trans (hqI ⟨(μ, x), hx.1⟩ hx)⟩

end CoreLean.WilsonLoop

end
