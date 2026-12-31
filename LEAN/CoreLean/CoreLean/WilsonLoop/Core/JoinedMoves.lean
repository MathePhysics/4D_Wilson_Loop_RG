module

public import CoreLean.WilsonLoop.Core.JoinedPairs
public import CoreLean.WilsonLoop.Core.MoveFamilies

@[expose] public section

/-!
# The condition of the chart for joined pairs

Core (`BALABAN_CORE.tex`), `thm:step-density`(iii): the pairs which are formed over a pair, "throughout the family of Definition `def:other-terms`", lie in the
domains of the old terms. The conditions are given on the closed segment from `-i` to `i`; since the domains are open and the segment is compact, they hold near it.

* `BaseForms.trim`: the forms with values in `𝔤^c`, cut off outside a set, and with a skew second form.
* `BaseNums.of_small`, `BaseNums.eventually`: the numbers of small forms are small, and those of a holomorphic family grow little near a point.
* `IsOldTerm.eventually_moves`: the moved pairs stay in an open domain, uniformly in the fields.
* `MovesInto.of_joined`: the condition of the chart for a joined pair.
-/

open Set Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput} {X : Set (Tor (ellT S.L S.mT))} {n : ℕ} {β t : ℝ}
  {V : Config N (SequenceAverages.N0 S)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- **The numbers of small forms are small**, for forms with values in `𝔤^c` and a skew form `K`. -/
theorem BaseNums.of_small (hV : ∀ μ x, V μ x ∈ G.carrier) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ P : BaseForms N S, P.IsLieC G →
    (∀ μ ν x, P.K ν μ x = -P.K μ ν x) → (∀ μ x, ‖P.A μ x‖ ≤ δ) → (∀ μ ν x, ‖P.K μ ν x‖ ≤ δ) → (∀ x, ‖P.ψ x‖ ≤ δ) → (∀ μ x, ‖P.p μ x‖ ≤ δ) →
      BaseNums G S X n β ε V P := by
  have hs := Lattices.sp_pos (k := S.k) S.Lpos n
  have ha := a0_pos S
  have hhol : ∀ γ : List (Bond (SequenceAverages.N0 S)), V.hol γ ∈ G.carrier := fun γ => WalkFamilies.hol_mem_G G fun t _ => WalkFamilies.val_mem_G G hV t
  -- the largest of the factors of the Hölder numbers
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ x x' : Fine, ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ n) ^ (-β) ≤ D := by
    obtain ⟨D, hD⟩ := (Set.finite_range fun q : Fine × Fine => ((Blocks.d1 q.1 q.2 : ℝ) / (S.L : ℝ) ^ n) ^ (-β)).bddAbove
    exact ⟨D, fun x x' => hD ⟨(x, x'), rfl⟩⟩
  have hd0 : ∀ x x' : Fine, 0 ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ n) ^ (-β) := fun x x' => by positivity
  have hD0 : 0 ≤ D := (hd0 0 0).trans (hD 0 0)
  obtain ⟨s, hsd⟩ : ∃ s, s = sp S.L S.k n := ⟨_, rfl⟩
  rw [← hsd] at hs
  obtain ⟨C, hC⟩ : ∃ C, C = s + s ^ 2 * ((a0 S)⁻¹ * 2) + s ^ 2 + s ^ 2 * (D * 2) + s ^ 3 + 1 := ⟨_, rfl⟩
  have c1 : 0 ≤ s ^ 2 * ((a0 S)⁻¹ * 2) := by positivity
  have c2 : 0 ≤ s ^ 2 * (D * 2) := by positivity
  have c3 : 0 ≤ s ^ 2 := by positivity
  have c4 : 0 ≤ s ^ 3 := by positivity
  have hC0 : 0 < C := by rw [hC]; linarith only [hs, c1, c2, c3, c4]
  refine ⟨ε / C, div_pos hε hC0, fun P hP hK bA bK bψ bp => ?_⟩
  have hδ : 0 ≤ ε / C := (div_pos hε hC0).le
  have hfin : ∀ {c m : ℝ}, c ≤ C → m ≤ c * (ε / C) → m ≤ ε := fun {c m} hc hm =>
    hm.trans ((mul_le_mul_of_nonneg_right hc hδ).trans_eq (mul_div_cancel₀ ε hC0.ne'))
  have h2 : ∀ {u : (Mat)ˣ} {M M' : Mat}, u ∈ G.carrier → ‖M‖ ≤ ε / C → ‖M'‖ ≤ ε / C → ‖Ad u M - M'‖ ≤ 2 * (ε / C) := fun {u M M'} hu h1 h2 => by
    have h3 := norm_sub_le (Ad u M) M'
    rw [SmallPlaquettes.norm_Ad_unitary G hu] at h3
    linarith only [h1, h2, h3]
  refine ⟨hP.A, hP.K, hP.ψ, hP.p, hK, hε.le, fun μ x _ => ?_, fun μ ν x _ => ?_, fun μ ν x _ _ => ?_, fun μ ν x x' γ _ _ _ _ _ => ?_, fun x _ => ?_,
    fun x x' γ _ _ _ _ => ?_, fun μ x _ => ?_⟩
  · rw [← hsd]
    exact hfin (c := s) (by rw [hC]; linarith only [c1, c2, c3, c4]) (mul_le_mul_of_nonneg_left (bA μ x) hs.le)
  · rw [← hsd]
    refine hfin (c := s ^ 2 * ((a0 S)⁻¹ * 2)) (by rw [hC]; linarith only [hs, c2, c3, c4]) ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ c3
    show ‖(aC S)⁻¹ • (Ad (V μ x) (P.A ν (x + unit _ μ)) - P.A ν x)‖ ≤ _
    rw [norm_smul, norm_inv, show ‖aC S‖ = a0 S from by rw [aC, Complex.norm_real, Real.norm_of_nonneg ha.le], mul_assoc]
    exact mul_le_mul_of_nonneg_left (h2 (hV μ x) (bA ν _) (bA ν x)) (inv_nonneg.2 ha.le)
  · rw [← hsd]
    exact hfin (c := s ^ 2) (by rw [hC]; linarith only [hs, c1, c2, c4]) (mul_le_mul_of_nonneg_left (bK μ ν x) c3)
  · rw [← hsd]
    refine hfin (c := s ^ 2 * (D * 2)) (by rw [hC]; linarith only [hs, c1, c3, c4]) ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hD x x') (h2 (hhol γ) (bK μ ν x') (bK μ ν x)) (norm_nonneg _) hD0) c3
  · rw [← hsd]
    exact hfin (c := s ^ 2) (by rw [hC]; linarith only [hs, c1, c2, c4]) (mul_le_mul_of_nonneg_left (bψ x) c3)
  · rw [← hsd]
    refine hfin (c := s ^ 2 * (D * 2)) (by rw [hC]; linarith only [hs, c1, c3, c4]) ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hD x x') (h2 (hhol γ) (bψ x') (bψ x)) (norm_nonneg _) hD0) c3
  · rw [← hsd]
    exact hfin (c := s ^ 3) (by rw [hC]; linarith only [hs, c1, c2, c3]) (mul_le_mul_of_nonneg_left (bp μ x) c4)

/-! ### The trimmed forms -/

/-- The projection to `𝔤^c`. -/
def toLieC (hG : G.LieInput) : Mat →L[ℂ] Mat := (G.lieCSubmodule hG).subtypeL.comp (JacZ.projC hG)

theorem toLieC_mem (M : Mat) : toLieC hG M ∈ G.lieC := (JacZ.projC hG M).2

theorem toLieC_of_mem {M : Mat} (hM : M ∈ G.lieC) : toLieC hG M = M := congrArg Subtype.val (JacZ.projC_mem hG ⟨M, hM⟩)

open Classical in
/-- **The forms with values in `𝔤^c`, cut off outside `X`, with a skew second form.** -/
def BaseForms.trim (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT))) (F : BaseForms N S) : BaseForms N S where
  A := fun μ x => if x ∈ bondsOf (fineSet S X) μ then toLieC hG (F.A μ x) else 0
  K := fun μ ν x => if μ ≠ ν ∧ PlaqIn (fineSet S X) μ ν x then toLieC hG ((1 / 2 : ℂ) • (F.K μ ν x - F.K ν μ x)) else 0
  ψ := fun x => if x ∈ fineSet S X then toLieC hG (F.ψ x) else 0
  p := fun μ x => if IsInteriorBond S (fineSet S X) μ x then toLieC hG (F.p μ x) else 0
  base := F.base

theorem BaseForms.trim_isLieC (F : BaseForms N S) : (F.trim hG X).IsLieC G := by
  have h0 : (0 : Mat) ∈ G.lieC := (G.lieCSubmodule hG).zero_mem
  refine ⟨fun μ x => ?_, fun μ ν x => ?_, fun x => ?_, fun μ x => ?_⟩ <;> simp only [BaseForms.trim] <;> split_ifs <;>
    first | exact toLieC_mem _ | exact h0

theorem BaseForms.trim_skew (F : BaseForms N S) (μ ν : Fin 4) (x : Fine) : (F.trim hG X).K ν μ x = -(F.trim hG X).K μ ν x := by
  simp only [BaseForms.trim]
  by_cases h : μ ≠ ν ∧ PlaqIn (fineSet S X) μ ν x
  · have h' : ν ≠ μ ∧ PlaqIn (fineSet S X) ν μ x := ⟨h.1.symm, RetainedSmallField.plaqIn_swap h.2⟩
    rw [ite_eq_left h, ite_eq_left h', ← map_neg, ← smul_neg, neg_sub]
  · have h' : ¬(ν ≠ μ ∧ PlaqIn (fineSet S X) ν μ x) := fun h1 => h ⟨h1.1.symm, RetainedSmallField.plaqIn_swap h1.2⟩
    rw [ite_eq_right h, ite_eq_right h', neg_zero]

/-- The trimmed forms are holomorphic everywhere if the forms are holomorphic where the conditions read them. -/
theorem FormsAnalyticAt.trim {F : ℂ → BaseForms N S} {z₀ : ℂ} (h : FormsAnalyticAt X F z₀) :
    (∀ μ x, AnalyticAt ℂ (fun z => ((F z).trim hG X).A μ x) z₀) ∧ (∀ μ ν x, AnalyticAt ℂ (fun z => ((F z).trim hG X).K μ ν x) z₀) ∧
      (∀ x, AnalyticAt ℂ (fun z => ((F z).trim hG X).ψ x) z₀) ∧ ∀ μ x, AnalyticAt ℂ (fun z => ((F z).trim hG X).p μ x) z₀ := by
  have hl : ∀ {f : ℂ → Mat}, AnalyticAt ℂ f z₀ → AnalyticAt ℂ (fun z => toLieC hG (f z)) z₀ := fun hf => ((toLieC hG).analyticAt _).comp hf
  refine ⟨fun μ x => ?_, fun μ ν x => ?_, fun x => ?_, fun μ x => ?_⟩ <;> simp only [BaseForms.trim] <;> split_ifs with hx
  · exact hl (h.A μ x hx)
  · exact analyticAt_const
  · exact hl (((h.K μ ν x hx.1 hx.2).sub (h.K ν μ x hx.1.symm (RetainedSmallField.plaqIn_swap hx.2))).fun_const_smul)
  · exact analyticAt_const
  · exact hl (h.ψ x hx)
  · exact analyticAt_const
  · exact hl (h.p μ x hx)
  · exact analyticAt_const

/-- The trimmed forms are real if the forms are real where the conditions read them. -/
theorem FormsReal.trim {F : BaseForms N S} (h : FormsReal G X F) : (F.trim hG X).IsReal G := by
  have h0 : (0 : Mat) ∈ G.lie := G.zero_mem_lie
  have hl : ∀ {M : Mat}, M ∈ G.lie → toLieC hG M ∈ G.lie := fun hM => by rwa [toLieC_of_mem (G.lie_subset_lieC hM)]
  refine ⟨fun μ x => ?_, fun μ ν x => ?_, fun x => ?_, fun μ x => ?_⟩ <;> simp only [BaseForms.trim] <;> split_ifs with hx
  · exact hl (h.A μ x hx)
  · exact h0
  · refine hl ?_
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, sub_eq_add_neg]
    exact G.smul_mem_lie (hG.add_mem _ (h.K μ ν x hx.1 hx.2) _ (G.neg_mem_lie (h.K ν μ x hx.1.symm (RetainedSmallField.plaqIn_swap hx.2)))) _
  · exact h0
  · exact hl (h.ψ x hx)
  · exact h0
  · exact hl (h.p μ x hx)
  · exact h0

/-! ### The moves near a point of the segment -/

variable {𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
  {f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ} {ϱ : ℝ}

/-- The moved pair depends on the field on the bonds of the set only. -/
theorem pairMove_agree_field {q : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)} {H H' : Form1 N (SequenceAverages.N0 S)}
    (h : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, H μ x = H' μ x) :
    (∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, (pairMove hG q H).1 μ x = (pairMove hG q H').1 μ x) ∧
      ∀ μ x, IsInteriorBond S (fineSet S X) μ x → (pairMove hG q H).2 μ x = (pairMove hG q H').2 μ x := by
  have e1 : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, expMul (aC S) H q.1 μ x = expMul (aC S) H' q.1 μ x := fun μ x hx => by
    show expU ((Complex.I * aC S) • H μ x) * q.1 μ x = expU ((Complex.I * aC S) • H' μ x) * q.1 μ x
    rw [h μ x hx]
  refine ⟨e1, fun μ x hx => ?_⟩
  show movedSecond S hG q.1 q.2 H 0 μ x = movedSecond S hG q.1 q.2 H' 0 μ x
  rw [movedSecond_zero, movedSecond_zero, current_congr_interior hG e1 hx]

/-- **The moved pairs over a holomorphic family of pairs stay in an open domain**, uniformly in the fields with bounded numbers. -/
theorem IsOldTerm.eventually_moves (h : IsOldTerm G X 𝔇 f ϱ) (hN : 2 * (S.L ^ n + 2) < SequenceAverages.N0 S) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {q : E → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)} {z₀ : E}
    (a1 : ∀ μ x, AnalyticAt ℂ (fun z => ((q z).1 μ x : Mat)) z₀) (a2 : ∀ μ x, AnalyticAt ℂ (fun z => (q z).2 μ x) z₀)
    (hq : ∀ᶠ z in 𝓝 z₀, IsComplexPair G (q z))
    (h0 : ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lieC) → FieldBounds S X n V β t H → pairMove hG (q z₀) H ∈ 𝔇) :
    ∀ᶠ z in 𝓝 z₀, ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lieC) → FieldBounds S X n V β t H → pairMove hG (q z) H ∈ 𝔇 := by
  classical
  -- the fields, cut off outside `X`, form a compact set
  obtain ⟨cut, hcut⟩ : ∃ cut : Form1 N (SequenceAverages.N0 S) → Form1 N (SequenceAverages.N0 S),
      cut = fun H μ x => if x ∈ bondsOf (fineSet S X) μ then H μ x else 0 := ⟨_, rfl⟩
  have hcut1 : ∀ H μ, ∀ x ∈ bondsOf (fineSet S X) μ, cut H μ x = H μ x := fun H μ x hx => by rw [hcut]; exact ite_eq_left hx
  have hsn := Lattices.sp_pos (k := S.k) S.Lpos n
  obtain ⟨𝒦, h𝒦⟩ : ∃ 𝒦 : Set (Form1 N (SequenceAverages.N0 S)),
      𝒦 = {H | FieldBounds S X n V β t H} ∩ ({H | ∀ ν x, H ν x ∈ G.lieC} ∩ Metric.closedBall 0 (|t| / sp S.L S.k n)) := ⟨_, rfl⟩
  have hcl : IsClosed {H : Form1 N (SequenceAverages.N0 S) | ∀ ν x, H ν x ∈ G.lieC} := by
    have e : {H : Form1 N (SequenceAverages.N0 S) | ∀ ν x, H ν x ∈ G.lieC} =
        ⋂ ν, ⋂ x, (fun H : Form1 N (SequenceAverages.N0 S) => H ν x) ⁻¹' (G.lieCSubmodule hG : Set Mat) := by
      ext H; simp only [Set.mem_iInter]; rfl
    rw [e]
    exact isClosed_iInter fun ν => isClosed_iInter fun x => (Submodule.isClosed_of_finiteDimensional _).preimage
      ((continuous_apply x).comp (continuous_apply ν))
  have hcomp : IsCompact 𝒦 := by
    rw [h𝒦]
    exact ((isCompact_closedBall _ _).inter_left hcl).inter_left (isClosed_fieldBounds X n V β t)
  have hmem : ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lieC) → FieldBounds S X n V β t H → cut H ∈ 𝒦 := fun H hH hb => by
    rw [h𝒦]
    refine ⟨FieldBounds.congr hN (fun μ x hx => (hcut1 H μ x hx).symm) hb, fun ν x => ?_, ?_⟩
    · rw [hcut]
      show (if x ∈ bondsOf (fineSet S X) ν then H ν x else 0) ∈ G.lieC
      split_ifs
      · exact hH ν x
      · exact (G.lieCSubmodule hG).zero_mem
    · rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => ?_
      rw [hcut]
      show ‖(if x ∈ bondsOf (fineSet S X) ν then H ν x else 0)‖ ≤ _
      split_ifs with hx
      · rw [le_div_iff₀ hsn, mul_comm]
        have h1 : ‖H ν x‖ ≤ sup1On S X H :=
          le_supOn (P := fun q : Fin 4 × Fine => q.2 ∈ bondsOf (fineSet S X) q.1) (f := fun q => ‖H q.1 q.2‖) (a := (ν, x)) hx
        exact ((mul_le_mul_of_nonneg_left h1 hsn.le).trans hb.sup).trans (le_abs_self t)
      · rw [norm_zero]; positivity
  -- the moved pair near a field of the compact set
  have hev : ∀ᶠ z in 𝓝 z₀, ∀ H ∈ 𝒦, pairMove hG (q z) (projF hG S H) ∈ 𝔇 := by
    refine hcomp.eventually_forall_of_forall_eventually (P := fun z H => pairMove hG (q z) (projF hG S H) ∈ 𝔇) fun H hH => ?_
    rw [h𝒦] at hH
    have hfst : ∀ {g : E → Mat}, AnalyticAt ℂ g z₀ → AnalyticAt ℂ (fun v : E × Form1 N (SequenceAverages.N0 S) => g v.1) (z₀, H) := fun {g} hg =>
      AnalyticAt.comp (g := g) (f := fun v : E × Form1 N (SequenceAverages.N0 S) => v.1) (x := (z₀, H)) hg analyticAt_fst
    obtain ⟨b1, b2⟩ := WilsonLoop.analyticAt_pairMove (hG := hG) (e₀ := (z₀, H)) (q := fun v : E × Form1 N (SequenceAverages.N0 S) => q v.1)
      (H := fun v : E × Form1 N (SequenceAverages.N0 S) => projF hG S v.2) (fun μ x => hfst (a1 μ x)) (fun μ x => hfst (a2 μ x))
      (fun μ x => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (((projF hG S).analyticAt _).comp analyticAt_snd) μ) x)
    refine h.nhds (φ := fun v : E × Form1 N (SequenceAverages.N0 S) => pairMove hG (q v.1) (projF hG S v.2)) b1 b2 ?_
      ((continuous_fst.continuousAt.eventually hq).mono fun v hv => hv.pairMove fun ν x => (JacZ.projC hG (v.2 ν x)).2)
    show pairMove hG (q z₀) (projF hG S H) ∈ 𝔇
    rw [projF_of_mem hH.2.1]
    exact h0 H hH.2.1 hH.1
  refine hev.mono fun z hz H hH hb => ?_
  have h1 := hz _ (hmem H hH hb)
  have h2 : ∀ ν x, cut H ν x ∈ G.lieC := by
    have h3 := hmem H hH hb
    rw [h𝒦] at h3
    exact h3.2.1
  rw [projF_of_mem h2] at h1
  obtain ⟨k1, k2⟩ := pairMove_agree_field (hG := hG) (q := q z) (hcut1 H)
  exact (h.congr _ _ k1 k2).1 h1

/-- **The numbers of a holomorphic family of forms** grow little near a point. -/
theorem BaseNums.eventually (hG : G.LieInput) (hV : ∀ μ x, V μ x ∈ G.carrier) {F : ℂ → BaseForms N S} {z₀ : ℂ} (hl : ∀ z, (F z).IsLieC G)
    (hsk : ∀ z μ ν x, (F z).K ν μ x = -(F z).K μ ν x)
    (hA : ∀ μ x, AnalyticAt ℂ (fun z => (F z).A μ x) z₀) (hK : ∀ μ ν x, AnalyticAt ℂ (fun z => (F z).K μ ν x) z₀)
    (hψ : ∀ x, AnalyticAt ℂ (fun z => (F z).ψ x) z₀) (hp : ∀ μ x, AnalyticAt ℂ (fun z => (F z).p μ x) z₀) (h0 : BaseNums G S X n β t V (F z₀))
    {t' : ℝ} (ht : t < t') : ∀ᶠ z in 𝓝 z₀, BaseNums G S X n β t' V (F z) := by
  obtain ⟨δ, hδ, H⟩ := BaseNums.of_small (X := X) (n := n) (β := β) (V := V) hV (sub_pos.2 ht)
  have hn : ∀ {g : ℂ → Mat}, AnalyticAt ℂ g z₀ → ∀ᶠ z in 𝓝 z₀, ‖g z + (-1 : ℂ) • g z₀‖ ≤ δ := fun {g} hg =>
    (hg.continuousAt.eventually (Metric.closedBall_mem_nhds (g z₀) hδ)).mono fun z hz => by
      rw [neg_one_smul, ← sub_eq_add_neg, ← dist_eq_norm]; exact hz
  filter_upwards [Filter.eventually_all.2 fun μ => Filter.eventually_all.2 fun x => hn (hA μ x),
    Filter.eventually_all.2 fun μ => Filter.eventually_all.2 fun ν => Filter.eventually_all.2 fun x => hn (hK μ ν x),
    Filter.eventually_all.2 fun x => hn (hψ x), Filter.eventually_all.2 fun μ => Filter.eventually_all.2 fun x => hn (hp μ x)] with z b1 b2 b3 b4
  have hm : ∀ {M M' : Mat}, M ∈ G.lieC → M' ∈ G.lieC → M + (-1 : ℂ) • M' ∈ G.lieC := fun h1 h2 =>
    (G.lieCSubmodule hG).add_mem h1 ((G.lieCSubmodule hG).smul_mem _ h2)
  have h1 := H ((F z).comb (-1) (F z₀)) ⟨fun μ x => hm ((hl z).A μ x) ((hl z₀).A μ x), fun μ ν x => hm ((hl z).K μ ν x) ((hl z₀).K μ ν x),
    fun x => hm ((hl z).ψ x) ((hl z₀).ψ x), fun μ x => hm ((hl z).p μ x) ((hl z₀).p μ x)⟩ (fun μ ν x => by
      show (F z).K ν μ x + (-1 : ℂ) • (F z₀).K ν μ x = -((F z).K μ ν x + (-1 : ℂ) • (F z₀).K μ ν x)
      rw [hsk z μ ν x, hsk z₀ μ ν x, smul_neg, neg_add]) b1 b2 b3 b4
  have h2 := h0.comb hG h1 (c := 1) (by rw [norm_one])
  have h3 : BaseNums G S X n β (t + (t' - t)) V { (F z₀).comb 1 ((F z).comb (-1) (F z₀)) with base := (F z).base } := { h2 with }
  have e : { (F z₀).comb 1 ((F z).comb (-1) (F z₀)) with base := (F z).base } = F z := by
    have e2 : ∀ M M' : Mat, M + (1 : ℂ) • (M' + (-1 : ℂ) • M) = M' := fun M M' => by rw [one_smul, neg_one_smul]; abel
    show BaseForms.mk _ _ _ _ _ = BaseForms.mk _ _ _ _ _
    congr 1
    · exact funext fun μ => funext fun x => e2 _ _
    · exact funext fun μ => funext fun ν => funext fun x => e2 _ _
    · exact funext fun x => e2 _ _
    · exact funext fun μ => funext fun x => e2 _ _
  rwa [e, add_sub_cancel] at h3

/-! ### The condition of the chart -/

/-- **The condition of the chart for a family of forms**: the conditions on the forms are those on the closed segment, for the trimmed forms. -/
theorem MovesInto.of_family (ho : IsOldTerm G X 𝔇 f ϱ) (hc : G.carrier ≤ G.complexified) (hU : ∀ μ x, V μ x ∈ G.carrier)
    (hN : 2 * (S.L ^ n + 2) < SequenceAverages.N0 S) {Fz : ℂ → BaseForms N S} (h2 : ∀ y ∈ Icc (-1 : ℝ) 1, FormsAnalyticAt X Fz (y * Complex.I))
    (h3 : ∀ᶠ r : ℝ in 𝓝 0, FormsReal G X (Fz r)) {Qj : Prop} {t₀ tb : ℝ} (htb : Qj → t₀ < tb)
    (hnum : ∀ y ∈ Icc (-1 : ℝ) 1, BaseNums G S X n β t₀ V ((Fz (y * Complex.I)).trim hG X))
    (hmem : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lieC) → FieldBounds S X n V β t H →
      pairMove hG (((Fz (y * Complex.I)).trim hG X).cfg V, ((Fz (y * Complex.I)).trim hG X).second V) H ∈ 𝔇) :
    MovesInto hG X n β t Qj tb V 𝔇 ((Fz Complex.I).trim hG X) := by
  obtain ⟨t₁, ht₀, ht₁⟩ : ∃ t₁ : ℝ, t₀ < t₁ ∧ (Qj → t₁ < tb) := by
    by_cases hj : Qj
    · have h5 := htb hj
      exact ⟨(t₀ + tb) / 2, by linarith only [h5], fun _ => by linarith only [h5]⟩
    · exact ⟨t₀ + 1, by linarith only, fun h => absurd h hj⟩
  have hl : ∀ z, ((Fz z).trim hG X).IsLieC G := fun z => BaseForms.trim_isLieC _
  -- the good parameters
  obtain ⟨O, hO⟩ : ∃ O : Set ℂ, O = {z | FormsAnalyticAt X Fz z ∧ BaseNums G S X n β t₁ V ((Fz z).trim hG X) ∧
      ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lieC) → FieldBounds S X n V β t H →
        pairMove hG (((Fz z).trim hG X).cfg V, ((Fz z).trim hG X).second V) H ∈ 𝔇} := ⟨_, rfl⟩
  have hgood : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), z ∈ O := fun y hy => by
    have ha' := h2 y hy
    obtain ⟨c1, c2, c3, c4⟩ := ha'.trim (hG := hG)
    have d1 : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), FormsAnalyticAt X Fz z := by
      have k1 : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ μ x, x ∈ bondsOf (fineSet S X) μ → AnalyticAt ℂ (fun z => (Fz z).A μ x) z :=
        Filter.eventually_all.2 fun μ => Filter.eventually_all.2 fun x => by
          by_cases hx : x ∈ bondsOf (fineSet S X) μ
          · exact (ha'.A μ x hx).eventually_analyticAt.mono fun z hz _ => hz
          · exact Eventually.of_forall fun z hx' => absurd hx' hx
      have k2 : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → AnalyticAt ℂ (fun z => (Fz z).K μ ν x) z :=
        Filter.eventually_all.2 fun μ => Filter.eventually_all.2 fun ν => Filter.eventually_all.2 fun x => by
          by_cases hx : μ ≠ ν ∧ PlaqIn (fineSet S X) μ ν x
          · exact (ha'.K μ ν x hx.1 hx.2).eventually_analyticAt.mono fun z hz _ _ => hz
          · exact Eventually.of_forall fun z h6 h7 => absurd ⟨h6, h7⟩ hx
      have k3 : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ x, x ∈ fineSet S X → AnalyticAt ℂ (fun z => (Fz z).ψ x) z :=
        Filter.eventually_all.2 fun x => by
          by_cases hx : x ∈ fineSet S X
          · exact (ha'.ψ x hx).eventually_analyticAt.mono fun z hz _ => hz
          · exact Eventually.of_forall fun z hx' => absurd hx' hx
      have k4 : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ μ x, IsInteriorBond S (fineSet S X) μ x → AnalyticAt ℂ (fun z => (Fz z).p μ x) z :=
        Filter.eventually_all.2 fun μ => Filter.eventually_all.2 fun x => by
          by_cases hx : IsInteriorBond S (fineSet S X) μ x
          · exact (ha'.p μ x hx).eventually_analyticAt.mono fun z hz _ => hz
          · exact Eventually.of_forall fun z hx' => absurd hx' hx
      have k5 : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ μ x, x ∈ bondsOf (fineSet S X) μ → AnalyticAt ℂ (fun z => (Fz z).base μ x) z :=
        Filter.eventually_all.2 fun μ => Filter.eventually_all.2 fun x => by
          by_cases hx : x ∈ bondsOf (fineSet S X) μ
          · exact (ha'.base μ x hx).eventually_analyticAt.mono fun z hz _ => hz
          · exact Eventually.of_forall fun z hx' => absurd hx' hx
      filter_upwards [k1, k2, k3, k4, k5] with z m1 m2 m3 m4 m5
      exact ⟨m1, m2, m3, m4, m5⟩
    have d2 := BaseNums.eventually hG hU hl (fun z => BaseForms.trim_skew _) c1 c2 c3 c4
      (hnum y hy) ht₀
    obtain ⟨f1, f2⟩ := analyticAt_forms V c1 c2 c3 c4
    have d3 := ho.eventually_moves hN f1 f2 (Eventually.of_forall fun z => (hl z).isComplexPair hG hc hU) (hmem y hy)
    filter_upwards [d1, d2, d3] with z m1 m2 m3
    rw [hO]
    exact ⟨m1, m2, m3⟩
  -- a neighbourhood of the segment
  obtain ⟨Sg, hSg⟩ : ∃ Sg : Set ℂ, Sg = (fun y : ℝ => (y : ℂ) * Complex.I) '' Icc (-1) 1 := ⟨_, rfl⟩
  have hSc : IsCompact Sg := hSg ▸ isCompact_Icc.image (Complex.continuous_ofReal.mul continuous_const)
  obtain ⟨δ, hδ, hδO⟩ := hSc.exists_thickening_subset_open isOpen_interior (t := interior O) fun z hz => by
    rw [hSg] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact mem_interior_iff_mem_nhds.2 (hgood y hy)
  obtain ⟨η, hη, hηr⟩ := Metric.eventually_nhds_iff.1 h3
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (δ / 2) η := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ lt_min (half_pos hδ) hη
  have hε1 : ε ≤ δ / 2 := hε ▸ min_le_left _ _
  have hε2 : ε ≤ η := hε ▸ min_le_right _ _
  have hseg : ∀ z ∈ segNhd ε, z ∈ O := fun z hz => by
    refine interior_subset (hδO (Metric.mem_thickening_iff.2 ⟨((max (-1) (min 1 z.im) : ℝ) : ℂ) * Complex.I, ?_, ?_⟩))
    · rw [hSg]
      exact ⟨_, ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, rfl⟩
    · obtain ⟨z1, z2⟩ := hz
      rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      have r1 : (z - ((max (-1) (min 1 z.im) : ℝ) : ℂ) * Complex.I).re = z.re := by simp
      have r2 : (z - ((max (-1) (min 1 z.im) : ℝ) : ℂ) * Complex.I).im = z.im - max (-1) (min 1 z.im) := by simp
      rw [r1, r2]
      have r3 : |z.im - max (-1) (min 1 z.im)| < ε := by
        obtain ⟨u1, u2⟩ := abs_lt.1 z2
        rcases le_total 1 z.im with v | v
        · rw [min_eq_left v, max_eq_right (by norm_num), abs_of_nonneg (by linarith only [v])]; linarith only [u2]
        · rw [min_eq_right v]
          rcases le_total (-1) z.im with v' | v'
          · rw [max_eq_right v', sub_self, abs_zero]; exact hε0
          · rw [max_eq_left v', abs_of_nonpos (by linarith only [v'])]; linarith only [u1]
      linarith only [z1, r3, hε1]
  rw [hO] at hseg
  have hsegt := fun z hz => (hseg z hz).1.trim (hG := hG)
  refine ⟨t₁, ε, fun z => (Fz z).trim hG X, ht₁, ⟨hε0, fun z hz => (hsegt z hz).1, fun z hz => (hsegt z hz).2.1, fun z hz => (hsegt z hz).2.2.1,
    fun z hz => (hsegt z hz).2.2.2, rfl, fun r hr => ?_, fun z hz => (hseg z hz).2.1⟩, fun z hz => (hseg z hz).2.2⟩
  have hr' : dist r 0 < η := by
    rw [Real.dist_eq, sub_zero]
    have h5 : |((r : ℂ)).re| < ε := hr.1
    rw [Complex.ofReal_re] at h5
    exact h5.trans_le hε2
  exact FormsReal.trim (hηr hr')

/-- **The condition of the chart for a joined pair**: the conditions on the pairs of the class are those of the closed segment, for the trimmed forms. -/
theorem MovesInto.of_joined (ho : IsOldTerm G X 𝔇 f ϱ) (hc : G.carrier ≤ G.complexified) {𝔓 : Set (PairData S N × BaseForms N S)}
    {p : PairData S N × BaseForms N S} (hU : ∀ μ x, p.1.U μ x ∈ G.carrier) (hN : 2 * (S.L ^ n + 2) < SequenceAverages.N0 S) (hX : X ⊆ p.1.X)
    (h : JoinedToReal G 𝔓 p) {Qj : Prop} {t₀ tb : ℝ} (htb : Qj → t₀ < tb)
    (hnum : ∀ p' ∈ 𝔓, p'.1.j = p.1.j → p'.1.Ω = p.1.Ω → p'.1.X = p.1.X → p'.1.U = p.1.U → BaseNums G S X n β t₀ p.1.U (p'.2.trim hG X))
    (hmem : ∀ p' ∈ 𝔓, p'.1.j = p.1.j → p'.1.Ω = p.1.Ω → p'.1.X = p.1.X → p'.1.U = p.1.U → ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lieC) →
      FieldBounds S X n p.1.U β t H → pairMove hG ((p'.2.trim hG X).cfg p.1.U, (p'.2.trim hG X).second p.1.U) H ∈ 𝔇) :
    MovesInto hG X n β t Qj tb p.1.U 𝔇 (p.2.trim hG X) := by
  obtain ⟨Pz, Fz, hP, hF, h1, h2, h3, h4⟩ := h
  have hs : fineSet S X ⊆ fineSet S p.1.X := preimage_mono hX
  rw [← hF]
  refine MovesInto.of_family (Fz := Fz) (t₀ := t₀) ho hc hU hN
    (fun y hy => by
      have ha := (h2 y hy).2.2
      exact ⟨fun μ x hx => ha.A μ x ⟨hs hx.1, hs hx.2⟩, fun μ ν x hne hx => ha.K μ ν x hne (plaqIn_mono S hs hx),
        fun x hx => ha.ψ x (hs hx), fun μ x hx => ha.p μ x (WalkFamilies.isInteriorBond_mono hs hx), fun μ x hx => ha.base μ x ⟨hs hx.1, hs hx.2⟩⟩)
    (h3.mono fun r hr => ⟨fun μ x hx => hr.2.A μ x ⟨hs hx.1, hs hx.2⟩, fun μ ν x hne hx => hr.2.K μ ν x hne (plaqIn_mono S hs hx),
      fun x hx => hr.2.ψ x (hs hx), fun μ x hx => hr.2.p μ x (WalkFamilies.isInteriorBond_mono hs hx), fun μ x hx => hr.2.base μ x ⟨hs hx.1, hs hx.2⟩⟩) htb (fun y hy => ?_) fun y hy => ?_
  · obtain ⟨e1, e2, e3, e4⟩ := h1 (y * Complex.I)
    exact hnum (Pz (y * Complex.I), Fz (y * Complex.I)) (h4 y hy) e1 e2 e3 e4
  · obtain ⟨e1, e2, e3, e4⟩ := h1 (y * Complex.I)
    exact hmem (Pz (y * Complex.I), Fz (y * Complex.I)) (h4 y hy) e1 e2 e3 e4

end CoreLean.WilsonLoop

end
