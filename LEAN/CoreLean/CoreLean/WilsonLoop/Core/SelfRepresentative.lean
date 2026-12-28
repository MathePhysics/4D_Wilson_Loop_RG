module

public import CoreLean.WilsonLoop.Core.DomainChangeClasses
public import CoreLean.WilsonLoop.Core.JoinedStepFamily

@[expose] public section

/-!
# A regular gauge field is a representative over itself

Core, `lem:regular-membership`, `prop:membership-background`: a gauge field with values in `G` which is regular on a margin of a set `X`, with its own current, is a pair of the space of the regular terms of
the scale `j` on `X`; its real part is the field itself, and its form is zero.

* `isOfSize_current`: the current of the field as a second entry.
* `exists_currentPair_rep`: **the pair is a representative**, for every sequence of domains.
-/

open Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField SequenceIndex WalkFamilies

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}

/-- **The current of a gauge field which is regular on a margin of `X`** has the size `γ` as a second entry: it is the third part of the entry, and the other parts are zero. -/
theorem isOfSize_current (hc : G.carrier ≤ G.complexified) {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {d t γ βd : ℝ} (hd : 0 ≤ d) (htγ : t ≤ γ) (hγ : 0 ≤ γ) {U V : Config N (SequenceAverages.N0 S)}
    (hU : ∀ μ x, U μ x ∈ G.carrier) (h1 : ∀ μ, ∀ x ∈ bondsOf (RetainedSmallField.fineSet S X) μ, U μ x = V μ x)
    (h2 : ∀ μ x, x ∈ bondsOf (RetainedSmallField.fineSet S (extSet S X d)) μ → SupportCont.Six (PlaqIn (RetainedSmallField.fineSet S (extSet S X d))) μ x →
      ‖current (SequenceAverages.a0 S : ℂ) hG V μ x‖ ≤ t / sp S.L S.k j ^ 3) (W : Config N (SequenceAverages.N0 S)) :
    IsOfSize S hG βd X W j γ (formValue S X (restrictForm S X (current (aC S) hG U))) := by
  have hs := Lattices.sp_pos (k := S.k) S.Lpos j
  have hX : RetainedSmallField.fineSet S X ⊆ RetainedSmallField.fineSet S (extSet S X d) := preimage_mono (subset_extSet S X hd)
  have hv : ∀ μ x, IsInteriorBond S (RetainedSmallField.fineSet S X) μ x → formValue S X (restrictForm S X (current (aC S) hG U)) μ x = current (aC S) hG U μ x := fun μ x hx =>
    formValue_on S (restrictForm S X (current (aC S) hG U)) hx.1
  have hz : sup2On S X (0 : Form2 N (SequenceAverages.N0 S)) = 0 := le_antisymm ((supOn_le_iff le_rfl).2 fun _ _ => by simp) (supOn_nonneg fun _ => norm_nonneg _)
  have hz' : holder2On S X j W βd (0 : Form2 N (SequenceAverages.N0 S)) = 0 := le_antisymm ((holderNormOn_le_iff le_rfl).2 fun _ _ _ _ _ _ _ _ => by simp [Ad]) holderNormOn_nonneg
  refine ⟨hγ, 0, 0, formValue S X (restrictForm S X (current (aC S) hG U)), ?_⟩
  exact
    { K_mem := fun _ _ _ _ _ => (G.lieCSubmodule hG).zero_mem
      ψ_mem := fun _ _ => (G.lieCSubmodule hG).zero_mem
      p_mem := fun μ x hx => by
        rw [hv μ x hx]
        exact G.lie_subset_lieC (current_mem_lie hG (SequenceAverages.a0 S) hU μ x)
      eq := fun μ x _ => by
        rw [WalkFamilies.Ds2_zero, WalkFamilies.D0_zero, Pi.zero_apply, Pi.zero_apply, zero_add, zero_add]
      K_sup := by rw [hz, mul_zero]; exact hγ
      K_holder := by rw [hz', mul_zero]; exact hγ
      ψ_sup := by rw [sup0On_zero, mul_zero]; exact hγ
      ψ_holder := by rw [holder0On_zero, mul_zero]; exact hγ
      p_sup := (le_div_iff₀' (pow_pos hs 3)).1 ((supOn_le_iff (div_nonneg hγ (pow_pos hs 3).le)).2 fun q hq => by
        rw [hv q.1 q.2 hq, current_congr_interior hG h1 hq]
        exact (h2 q.1 q.2 ⟨hX hq.1.1, hX hq.1.2⟩ fun ν hν =>
          ⟨plaqIn_swap (plaqIn_mono S hX (hq.2 ν hν).1), plaqIn_swap (plaqIn_mono S hX (hq.2 ν hν).2)⟩).trans (div_le_div_of_nonneg_right htγ (pow_pos hs 3).le))
      K_skew := fun _ _ _ _ _ => by simp }

/-- **A gauge field with its own current is a representative over itself, with the form zero** (`lem:regular-membership`), if it is regular on a margin of the set; the sequence of domains is arbitrary. -/
theorem exists_currentPair_rep (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hc : G.carrier ≤ G.complexified)
    (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) {m₁ R₁ : ℕ} (hSize : 2 ≤ R₁ * R₀.L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ c₅ cdl Crm c : ℝ, 0 < c₅ ∧ 0 < cdl ∧ 0 < Crm ∧ 0 < c ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → m₁ ≤ S.mM →
      S.L * (R₁ * S.L ^ m₁) ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ {X : Set (Tor (ellT S.L S.mT))} {t α₀ α₁ : ℝ}, 0 < t → 20 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ S.mM * t ≤ c₅ → (S.L : ℝ) ^ S.mM * (t + t) ≤ cdl →
      Real.sqrt N * t ≤ 1 / 512 → t ≤ 1 / 512 → Crm * (t + t) ≤ α₀ → t ≤ α₀ → t ≤ α₁ → (S.L : ℝ) ^ 2 * α₀ ≤ c → (S.L : ℝ) * α₁ ≤ c →
    ∀ {U : Config N (SequenceAverages.N0 S)}, (∀ μ x, U μ x ∈ G.carrier) → HasMargin hG S j X ((R₁ * S.L ^ m₁ : ℕ) * sp S.L S.k j) t U →
      PairSpaceRep Q j X α₀ α₁ α₀ (currentPair S hG X U) (restrictSupport S (RetainedSmallField.fineSet S X) U) 0 := by
  obtain ⟨c₅, cdl, Crm, _, hc₅, hcdl, hCrm, -, hreg⟩ := regular_membership G hG hGc hconn R₀ hR₀ P₀ hP₀ hSize hBox
  obtain ⟨c, hc', hag⟩ := exists_agreeAt G hG hGc hconn R₀ P₀ hP₀
  refine ⟨c₅, cdl, Crm, c, hc₅, hcdl, hCrm, hc', ?_⟩
  intro S Q hSL hSame hϱ hmc hm₁ hRM j hj X t α₀ α₁ ht n1 n2 n3 n4 n5 n6 n7 n8 n9 U hU hmar
  have hs := Lattices.sp_pos (k := S.k) S.Lpos j
  have hα₀ : 0 ≤ α₀ := ht.le.trans n6
  -- the sequence with the domains `T` up to the scale `j` and empty domains above
  have h4 : ∀ i, 1 ≤ i → i < S.k → ((fullSeq S j hj).Ω i)ᶜ.Nonempty → ((fullSeq S j hj).Ω (i + 1)).Nonempty →
      ((27 * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k i < setDist ((fullSeq S j hj).Ω i)ᶜ ((fullSeq S j hj).Ω (i + 1)) := fun i _ _ h h' => by
    change ((if i ≤ j then univ else ∅ : Set (Tor (ellT S.L S.mT)))ᶜ).Nonempty at h
    change (if i + 1 ≤ j then univ else ∅ : Set (Tor (ellT S.L S.mT))).Nonempty at h'
    by_cases hij : i ≤ j
    · rw [ite_eq_left hij, compl_univ] at h
      exact absurd h not_nonempty_empty
    · rw [ite_eq_right (by omega)] at h'
      exact absurd h' not_nonempty_empty
  refine (hag S Q hSL hSame hϱ hmc 27 (by norm_num) (fullSeq S j hj).Ω (fullSeq S j hj).Ω_zero (fullSeq S j hj).Ω_succ (fullSeq S j hj).Ω_top (fullSeq S j hj).cubes h4 hj n8 n9 hα₀ (ht.trans_le n7) le_rfl le_rfl
    X _ _ _).2 ?_
  obtain ⟨V, v1, v2, v3, v4⟩ := hmar
  have hmcM : Q.mc ≤ S.mM := by
    refine (Nat.pow_le_pow_iff_right (show 1 < S.L by omega)).1 (le_trans ?_ hmc)
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hfz : formValue S X (0 : XBonds S X → Matrix (Fin N) (Fin N) ℂ) = 0 := funext fun μ => funext fun x => by
    unfold formValue
    split_ifs <;> rfl
  have hd : (0 : ℝ) ≤ (R₁ * S.L ^ m₁ : ℕ) * sp S.L S.k j := mul_nonneg (Nat.cast_nonneg _) hs.le
  refine (hreg (setDomains S 27 (by norm_num) (fullSeq S j hj).Ω (fullSeq S j hj).Ω_zero (fullSeq S j hj).Ω_succ (fullSeq S j hj).Ω_top (fullSeq S j hj).cubes h4)
    (PairSetting.changeDomains (S := S) 27 (by norm_num) (fullSeq S j hj).Ω (fullSeq S j hj).Ω_zero (fullSeq S j hj).Ω_succ (fullSeq S j hj).Ω_top (fullSeq S j hj).cubes h4 Q) hSL hSame hϱ (le_refl 27) hmcM hmc hm₁ hRM hj X
    (fun z _ => by change z ∈ (if j ≤ j then univ else ∅ : Set (Tor (ellT S.L S.mT))); rw [ite_eq_left le_rfl]; exact mem_univ z) (γ₀ := α₀) ht ht n1 n2 n3 n4
    (currentPair S hG X U) (restrictSupport S (RetainedSmallField.fineSet S X) U) 0 V (fun μ x hx hx' => v2 μ x ⟨hx, hx'⟩)
    (HasMargin.baseFieldBounds (S := setDomains S 27 (by norm_num) (fullSeq S j hj).Ω (fullSeq S j hj).Ω_zero (fullSeq S j hj).Ω_succ (fullSeq S j hj).Ω_top (fullSeq S j hj).cubes h4) ht.le
      (fun i hi => ite_eq_right (by omega)) v3 v4)
    (fun b => v1 b.val.1 b.val.2 b.2) (fun _ => (G.lieCSubmodule hG).zero_mem) ?_ ?_ (fun b => G.lie_subset_lieC (current_mem_lie hG (SequenceAverages.a0 S) hU _ _)) ?_ fun b => ?_).2 α₀ α₁ α₀ n5 n7 le_rfl
  · change sp S.L S.k j * sup1On S X (formValue S X 0) ≤ t
    rw [hfz, show sup1On S X (0 : Form1 N (SequenceAverages.N0 S)) = 0 from le_antisymm ((supOn_le_iff le_rfl).2 fun _ _ => by simp) (supOn_nonneg fun _ => norm_nonneg _), mul_zero]
    exact ht.le
  · change sp S.L S.k j ^ 2 * supGradOn S X _ (formValue S X 0) ≤ t
    rw [hfz]
    have hg : ∀ W : Config N (SequenceAverages.N0 S), sp S.L S.k j ^ 2 * supGradOn S X W (0 : Form1 N (SequenceAverages.N0 S)) ≤ t := fun W => by
      rw [show supGradOn S X W (0 : Form1 N (SequenceAverages.N0 S)) = 0 from
        le_antisymm ((supOn_le_iff le_rfl).2 fun _ _ => by simp [Transports.gradU, Dfw, Ad]) (supOn_nonneg fun _ => norm_nonneg _), mul_zero]
      exact ht.le
    exact hg _
  · exact IsOfSize.changeDomains (isOfSize_current hc hd n6 hα₀ hU v1 v4 _)
  · change U b.1.1 b.1.2 = expU ((Complex.I * aC S) • (0 : Matrix (Fin N) (Fin N) ℂ)) * U b.1.1 b.1.2
    rw [smul_zero, expU_zero, one_mul]

end CoreLean.WilsonLoop

end
